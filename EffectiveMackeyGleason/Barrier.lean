import EffectiveMackeyGleason.TerminalMix

open MeasureTheory Set intervalIntegral Finset Filter Topology
noncomputable section
namespace EffectiveMackeyGleason.Barrier
open Mirror (h power potential sample Tails)
open TerminalMix (y grid)

def ratio (r : ℝ) := power (2*(1-2*r)/(1-r)) / 2

structure Law (r : ℝ) (R : ℝ → ℝ) : Prop where
  range : ∀ t ∈ Icc (0:ℝ) 1, R t ∈ Icc (0:ℝ) 1
  decreasing : AntitoneOn R (Icc (0:ℝ) 1)
  mean : (∫ t in (0:ℝ)..1, R t) = r
  cap : ∀ t ∈ Ioc (0:ℝ) 1, R t ≤ 2*r

variable {r : ℝ} {R L : ℝ → ℝ}

theorem of_tails (p : Tails r R L) : Law r R := by
  refine ⟨p.range,p.decreasing,p.mean,?_⟩
  intro t ht
  have ht' : t/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  have h₁ := p.order (1-t/2) (by constructor <;> linarith [ht'.1,ht'.2])
    (1-t/4) (by constructor <;> linarith [ht'.1,ht'.2]) (by linarith [ht'.1])
  have h₂ := p.decreasing (show t/2 ∈ Icc (0:ℝ) 1 from ⟨ht'.1.le,ht'.2.le⟩)
    ⟨ht.1.le,ht.2⟩ (by linarith [ht.1])
  linarith [p.reflection _ ht', (p.range (1-t/4)
    (by constructor <;> linarith [ht.1,ht.2])).1]

theorem Law.integrable (p : Law r R) : IntervalIntegrable R volume 0 1 :=
  AntitoneOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; exact p.decreasing)

theorem Law.comp (p : Law r R) {F : ℝ → ℝ} (hc : Continuous F) {B : ℝ}
    (hb : ∀ x ∈ Icc (0:ℝ) 1, F x ∈ Icc (0:ℝ) B) :
    IntervalIntegrable (fun t => F (R t)) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  refine (intervalIntegrable_const : IntervalIntegrable (fun _ => B) volume 0 1).1.mono'
    (hc.comp_aestronglyMeasurable p.integrable.1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hF := hb _ (p.range _ ⟨ht.1.le,ht.2⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg hF.1]
  exact hF.2

theorem Law.lower (p : Law r R) {F : ℝ → ℝ} {c : ℝ}
    (hf : IntervalIntegrable (fun t => F (R t)) volume 0 1)
    (hc : ∀ x ∈ Icc (0:ℝ) (2*r), c*x ≤ F x) :
    c*r ≤ ∫ t in (0:ℝ)..1, F (R t) := by
  calc
    _ = ∫ t in (0:ℝ)..1, c*R t := by rw [intervalIntegral.integral_const_mul,p.mean]
    _ ≤ _ := by
      apply integral_mono_on_of_le_Ioo zero_le_one (p.integrable.const_mul _) hf
      intro t ht
      exact hc _ ⟨(p.range _ ⟨ht.1.le,ht.2.le⟩).1,p.cap t ⟨ht.1,ht.2.le⟩⟩

theorem Law.grid_lower (p : Law r R) {F : ℝ → ℝ} {c : ℝ} (h0 : 0 ≤ c)
    (hc : ∀ x ∈ Icc (0:ℝ) (2*r), c*x ≤ F x) {m : ℕ} (hm : 0 < m) :
    c*(r-1/(m:ℝ)) ≤ grid m F R := by
  have e := TerminalMix.right_grid (F := fun x => -x) (G := fun x => -x) (B := 1)
    hm p.range p.decreasing p.integrable.neg
    (by intro a b _ hab _; exact ⟨neg_le_neg hab,le_rfl⟩)
    (by intro x hx z hz; change -x - -z ≤ 1; linarith [hx.1,hz.2])
  unfold grid at *
  rw [intervalIntegral.integral_neg,p.mean,Finset.sum_neg_distrib,neg_div] at e
  have hp : (0:ℝ) < m := by positivity
  refine (mul_le_mul_of_nonneg_left (show r-1/(m:ℝ) ≤
    (∑ i ∈ Finset.range m, R (((i:ℝ)+1)/m))/(m:ℝ) by linarith only [e]) h0).trans ?_
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ hp.le
  apply sum_le_sum
  intro i hi
  have ht : ((i:ℝ)+1)/m ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast mem_range.mp hi)⟩
  exact hc _ ⟨(p.range _ ⟨ht.1.le,ht.2⟩).1,p.cap _ ht⟩

theorem chord (hr : r ∈ Ioc (0:ℝ) (1/2)) (x : ℝ) (hx : x ∈ Icc (0:ℝ) (2*r)) :
    h (2*r)/(2*r)*x ≤ h x := by
  have hr0 := hr.1
  have h2 : 0 < 2*r := by positivity
  let a := x/(2*r)
  have ha : 0 ≤ a := div_nonneg hx.1 h2.le
  have ha1 : a ≤ 1 := (div_le_one h2).mpr hx.2
  have he : a*(2*r) = x := div_mul_cancel₀ x h2.ne'
  have hy := (TerminalMix.y_mem (show 2*r ∈ Icc (0:ℝ) 1 from
    ⟨h2.le,by linarith [hr.2]⟩)).1
  have e := Mirror.power_mix hy (le_refl (0:ℝ)) ha (sub_nonneg.mpr ha1)
    (by ring : a+(1-a)=1)
  have hle : a*y (2*r) ≤ y x := by
    unfold y
    rw [show a*(4*(2*r)*(1-2*r)) = 4*(a*(2*r))*(1-2*r) by ring,he]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hx.1]
  have he' : power 0 = 0 := Real.zero_rpow (by norm_num)
  simp only [he',mul_zero,add_zero] at e
  have ep := e.trans (Real.rpow_le_rpow (mul_nonneg ha hy) hle (by norm_num))
  change power (y (2*r))/2/(2*r)*x ≤ power (y x)/2
  rw [show power (y (2*r))/2/(2*r)*x = a*power (y (2*r))/2 by unfold a; ring]
  exact div_le_div_of_nonneg_right ep (by norm_num)

theorem ratio_eq (hr : r ∈ Ioc (0:ℝ) (1/2)) :
    ratio r * h r = h (2*r)/2 := by
  have hr1 : r < 1 := by linarith [hr.2]
  have h₁ : 0 ≤ 2*(1-2*r)/(1-r) :=
    div_nonneg (by linarith [hr.2]) (by linarith)
  have h₂ := (TerminalMix.y_mem (show r ∈ Icc (0:ℝ) 1 from ⟨hr.1.le,hr1.le⟩)).1
  have e : 2*(1-2*r)/(1-r)*y r = y (2*r) := by
    unfold y
    field_simp [sub_ne_zero.mpr hr1.ne']
    ring
  change power (2*(1-2*r)/(1-r))/2 * (power (y r)/2) = power (y (2*r))/2/2
  unfold power
  rw [← e,Real.mul_rpow h₁ h₂]
  ring

theorem continuous_lower (p : Law r R) (hr : r ∈ Ioc (0:ℝ) (1/2)) :
    ratio r * h r ≤ potential R := by
  rw [ratio_eq hr,show h (2*r)/2 = h (2*r)/(2*r)*r by
    have := hr.1
    field_simp
    ring]
  exact p.lower (p.comp (F := h) (by unfold h power; fun_prop (disch := norm_num))
    (fun _ hx => ⟨Mirror.h_nonneg hx,Mirror.h_le_half hx⟩)) (chord hr)

theorem sampled_lower (p : Law r R) (hr : r ∈ Ioc (0:ℝ) (1/2)) {m : ℕ} (hm : 0 < m) :
    ratio r * h r - h (2*r)/(2*r)/m ≤ sample m R := by
  have hp := hr.1
  have hn := Mirror.h_nonneg (show 2*r ∈ Icc (0:ℝ) 1 from
    ⟨by positivity,by linarith [hr.2]⟩)
  rw [ratio_eq hr]
  refine le_trans (le_of_eq ?_) (p.grid_lower (by positivity) (chord hr) hm)
  field_simp
  ring

theorem h_pos (hr : r ∈ Ioc (0:ℝ) (1/2)) : 0 < h r := by
  have h0 := hr.1
  have h1 : 0 < 1-r := by linarith [hr.2]
  unfold h power
  positivity

theorem explicit_ratio : ratio (1/256) = power (508/255) / 2 := by
  unfold ratio
  norm_num

theorem strict_ratio : 3/4 < ratio (1/256) := by
  rw [explicit_ratio]
  have h₁ : (3/2:ℝ)^3 < power (508/255)^3 := by
    rw [Mirror.power_cube (by norm_num)]
    norm_num
  have h₂ : (3/2:ℝ) < power (508/255) := by
    by_contra! e
    exact (not_le.mpr h₁) (pow_le_pow_left₀ (by unfold power; positivity) e _)
  linarith

theorem strict_lower (p : Law (1/256) R) : 3/4*h (1/256) < potential R :=
  (mul_lt_mul_of_pos_right strict_ratio (h_pos (by norm_num))).trans_le
    (continuous_lower p (by norm_num))

theorem quadratic_lower (p : Law r R) (hr : r ∈ Ioc (0:ℝ) (1/2)) :
    (1-2*r)/(1-r) * (r*(1-r)) ≤ ∫ t in (0:ℝ)..1, R t*(1-R t) := by
  have h1 : 0 < 1-r := by linarith [hr.2]
  rw [show (1-2*r)/(1-r) * (r*(1-r)) = (1-2*r)*r by field_simp; ring]
  apply p.lower (F := fun x => x*(1-x))
  · apply p.comp (F := fun x => x*(1-x)) (B := 1) (by fun_prop)
    intro x hx
    exact ⟨mul_nonneg hx.1 (sub_nonneg.mpr hx.2),by linarith [hx.2,sq_nonneg x]⟩
  intro x hx
  rw [mul_comm (1-2*r)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 1) hx.1

theorem reciprocal_limit :
    Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem ratio_limit :
    Tendsto (fun n : ℕ => ratio (1/(n:ℝ))) atTop (𝓝 ((2:ℝ)^(-1/3:ℝ))) := by
  have hc : ContinuousAt ratio 0 := by unfold ratio power; fun_prop (disch := norm_num)
  have he : ratio 0 = (2:ℝ)^(-1/3:ℝ) := by
    norm_num [ratio,power]
    rw [show (-(1/3):ℝ) = 2/3-1 by ring,Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [← he]
  exact hc.tendsto.comp reciprocal_limit

theorem quadratic_limit :
    Tendsto (fun n : ℕ => (1-2*(1/(n:ℝ)))/(1-1/(n:ℝ))) atTop (𝓝 1) := by
  have hc : ContinuousAt (fun x : ℝ => (1-2*x)/(1-x)) 0 := by fun_prop (disch := norm_num)
  simpa [Function.comp_def] using hc.tendsto.comp reciprocal_limit

theorem sample_obstruction (p : Law r R) (hr : r ∈ Ioc (0:ℝ) (1/2))
    {c : ℝ} (hc : c < ratio r) {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, c*h r + err m < sample m R := by
  have hlim : Tendsto (fun m : ℕ => h (2*r)/(2*r)/(m:ℝ) + err m) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun m : ℕ => h (2*r)/(2*r)/(m:ℝ)) atTop (𝓝 0)).add he
  filter_upwards [eventually_gt_atTop 0, hlim.eventually
    (gt_mem_nhds (sub_pos.mpr (mul_lt_mul_of_pos_right hc (h_pos hr))))] with m hm hε
  change h (2*r)/(2*r)/m + err m < ratio r*h r - c*h r at hε
  linarith only [hε,sampled_lower p hr hm]

end EffectiveMackeyGleason.Barrier
