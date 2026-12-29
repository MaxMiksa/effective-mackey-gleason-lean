import EffectiveMackeyGleason.JointRegularity

/-! The maximum over the full feasible interval, and the dual operator. -/

open MeasureTheory Set intervalIntegral
noncomputable section
namespace EffectiveMackeyGleason.Joint

def objective (g : ℕ) (r T u x : ℝ) : ℝ :=
  (potential g (r-x) + potential g (r+x))/2 + T*u*x

def maximum (g : ℕ) (r T u : ℝ) : ℝ :=
  sSup (objective g r T u '' Icc 0 r)

theorem objective_continuous (g : ℕ) (r T u : ℝ) :
    ContinuousOn (objective g r T u) (Icc 0 r) := by
  have hl : ContinuousOn (fun x => potential g (r-x)) (Icc 0 r) :=
    (potential_continuous g).comp (continuous_const.sub continuous_id').continuousOn
      (fun _ hx => sub_nonneg.mpr hx.2)
  have hh : ContinuousOn (fun x => potential g (r+x)) (Icc 0 r) :=
    (potential_continuous g).comp (continuous_const.add continuous_id').continuousOn
      (fun _ hx => add_nonneg (hx.1.trans hx.2) hx.1)
  exact ((hl.add hh).div_const _).add (continuous_const.mul continuous_id').continuousOn

theorem maximum_attained (g : ℕ) {r : ℝ} (hr : 0 ≤ r) (T u : ℝ) :
    ∃ x ∈ Icc (0:ℝ) r, maximum g r T u = objective g r T u x ∧
      ∀ y ∈ Icc (0:ℝ) r, objective g r T u y ≤ objective g r T u x := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr)
    (objective_continuous g r T u)
  have h : IsGreatest (objective g r T u '' Icc 0 r) (objective g r T u x) := by
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  exact ⟨x,hx,h.csSup_eq,fun _ hy => hm hy⟩

theorem le_maximum (g : ℕ) (T u : ℝ) {r x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ r) :
    (potential g (r-x) + potential g (r+x))/2 + T*u*x ≤ maximum g r T u := by
  obtain ⟨_,_,e,h⟩ := maximum_attained g (hx.trans hx') T u
  rw [e]
  exact h x ⟨hx,hx'⟩

theorem maximum_gap (g : ℕ) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (u v : ℝ) :
    |maximum g r T u - maximum g r T v| ≤ T*r*|u-v| := by
  have aux (a b : ℝ) : maximum g r T a - maximum g r T b ≤ T*r*|a-b| := by
    obtain ⟨x,hx,e,_⟩ := maximum_attained g hr T a
    rw [e, objective]
    have h : T*x*(a-b) ≤ T*r*|a-b| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hT hx.1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hT) (abs_nonneg _))
    linarith only [h, le_maximum g T b hx.1 hx.2]
  exact abs_sub_le_iff.mpr ⟨aux u v, by rw [abs_sub_comm u v]; exact aux v u⟩

theorem maximum_continuous (g : ℕ) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) :
    Continuous (maximum g r T) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hp : 0 < T*r+1 := by positivity
  refine ⟨ε/(T*r+1), by positivity, ?_⟩
  intro y hy
  rw [Real.dist_eq, lt_div_iff₀ hp] at hy
  rw [Real.dist_eq]
  linarith [maximum_gap g hr hT y x, abs_nonneg (y-x)]

theorem Certified.integral_le {g d v h p : ℕ} (s : Certified g d v h p)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ 8 ∧
      (∫ u in (0:ℝ)..1, Joint.maximum g r T u) ≤ potential h r + T*(20/41)*r*(1-r) := by
  obtain ⟨i,z,hi,hz,hz',e⟩ := cell_partition (n := 512) (by decide) (y := 1024*r)
    (by linarith) (by norm_num; linarith)
  have ht : (price d i:ℝ) ≤ 511 := by exact_mod_cast (s.common i hi).2.1
  refine ⟨(price d i:ℝ)/64, by positivity, by linarith, ?_⟩
  apply le_trans _ (s.cover_integral hi hz hz' e)
  apply intervalIntegral.integral_mono_on zero_le_one
    ((maximum_continuous g hr (by positivity)).intervalIntegrable 0 1)
    ((continuous_cover _ _ _ _).intervalIntegrable 0 1)
  intro u hu
  obtain ⟨x,hx,he,_⟩ := maximum_attained g hr ((price d i:ℝ)/64) u
  rw [he]
  exact cover_bound g i _ hz hz' e hu.1 hx.1 hx.2

end EffectiveMackeyGleason.Joint
