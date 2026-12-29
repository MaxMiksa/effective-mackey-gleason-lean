import EffectiveMackeyGleason.Joint
import EffectiveMackeyGleason.Mirror

/-! Reflection for closed and open spectral tails. The price is chosen
before the cut, and is not divided by the trace. -/

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.Joint

variable {r : ℝ} {R L : ℝ → ℝ}

def average (g : ℕ) (R : ℝ → ℝ) := ∫ t in (0:ℝ)..1, potential g (R t)

def sample (g m : ℕ) (R : ℝ → ℝ) :=
  (∑ i ∈ Finset.range m, potential g (R (((i:ℝ)+1)/m)))/(m:ℝ)

theorem tail_integrable (g : ℕ) (p : Mirror.Tails r R L) :
    IntervalIntegrable (fun t => potential g (R t)) volume 0 1 := by
  let f := fun x : ℝ => potential g (max x 0)
  have hc : Continuous f :=
    (potential_continuous g).comp_continuous (continuous_id'.max continuous_const)
      (fun x => show (0:ℝ) ≤ max x 0 from le_max_right x 0)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.norm.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have he : (fun t => potential g (R t)) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun t => f (R t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold f
    rw [max_eq_left (p.range t ⟨ht.1.le,ht.2⟩).1]
  apply IntegrableOn.congr_fun_ae _ he.symm
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ => C) volume 0 1).1.mono'
    (hc.comp_aestronglyMeasurable p.integrable.1.1.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC ⟨R t,p.range t ⟨ht.1.le,ht.2⟩,rfl⟩

theorem reflected_pair (n : ℕ) (hn : n ≤ 7) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : b ≤ a)
    (he : a+b = 2*r) (T u : ℝ) :
    (potential (grid n) a + potential (grid n) b)/2 + T*u*(a-r) ≤
      maximum (grid n) (Mirror.side r) T u := by
  have h₀ : 0 ≤ a-r := by linarith
  have h₁ : a-r ≤ Mirror.side r := le_min (by linarith [hb.1]) (by linarith [ha.2])
  have h := le_maximum (grid n) T u h₀ h₁
  unfold Mirror.side at h
  rcases le_total r (1-r) with hr | hr
  · rw [min_eq_left hr, show r-(a-r) = b by linarith, show r+(a-r) = a by ring,
      add_comm (potential (grid n) b)] at h
    simpa only [Mirror.side, min_eq_left hr] using h
  · rw [min_eq_right hr, show 1-r-(a-r) = 1-a by ring, show 1-r+(a-r) = 1-b by linarith,
      grid_reflect n hn ha.1 ha.2, grid_reflect n hn hb.1 hb.2] at h
    simpa only [Mirror.side, min_eq_right hr] using h

theorem tail_compare (n : ℕ) (hn : n ≤ 7) (p : Mirror.Tails r R L)
    (hr : r ∈ Icc (0:ℝ) 1) {T : ℝ} (hT : 0 ≤ T) :
    average (grid n) R + T * Mirror.moment r R ≤
      ∫ u in (0:ℝ)..1, maximum (grid n) (Mirror.side r) T u := by
  let f := fun t => potential (grid n) (R t) + T*((R t-r)*(1-2*t))
  have hH := tail_integrable (grid n) p
  have hM : IntervalIntegrable (fun t => (R t-r)*(1-2*t)) volume 0 1 :=
    (p.integrable.1.sub intervalIntegrable_const).mul_continuousOn (by fun_prop)
  have hf : IntervalIntegrable f volume 0 1 := hH.add (hM.const_mul T)
  have he : average (grid n) R + T * Mirror.moment r R = ∫ t in (0:ℝ)..1, f t := by
    unfold f average Mirror.moment
    rw [integral_add hH (hM.const_mul T), intervalIntegral.integral_const_mul]
  obtain ⟨hiF,eq⟩ := Mirror.fold_integral hf
  rw [he,← eq,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  have hc := maximum_continuous (grid n) (Mirror.side_facts hr).1 hT
  apply MeasureTheory.integral_mono_ae hiF.1 (hc.intervalIntegrable 0 1).1
  filter_upwards [p.mirror,ae_restrict_mem measurableSet_Ioc] with u hm hu
  obtain ⟨hu0,hu1⟩ := hu
  have hl : Mirror.lo u ∈ Icc (0:ℝ) 1 := by unfold Mirror.lo; constructor <;> linarith
  have hh : Mirror.hi u ∈ Icc (0:ℝ) 1 := by unfold Mirror.hi; constructor <;> linarith
  have hab := p.decreasing hl hh (by unfold Mirror.lo Mirror.hi; linarith)
  have hle := reflected_pair n hn (p.range _ hl) (p.range _ hh) hab hm T u
  change (f (Mirror.lo u) + f (Mirror.hi u))/2 ≤ maximum (grid n) (Mirror.side r) T u
  unfold f
  rw [show 1-2*Mirror.lo u = u by unfold Mirror.lo; ring,
    show 1-2*Mirror.hi u = -u by unfold Mirror.hi; ring]
  linarith only [hle,congrArg (fun z => T*z*u) hm]

end EffectiveMackeyGleason.Joint
