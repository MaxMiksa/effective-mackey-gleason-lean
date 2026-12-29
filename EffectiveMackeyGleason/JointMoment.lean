import EffectiveMackeyGleason.JointMaximum

/-! A common price for a finite distribution of paired observations. -/

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.Joint

theorem paired_integral (g : ℕ) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T)
    (x : ℝ → ℝ) (hx : ∀ u ∈ Ioo (0:ℝ) 1, x u ∈ Icc 0 r)
    (hf : IntervalIntegrable (fun u => (potential g (r-x u) + potential g (r+x u))/2)
      volume 0 1)
    (hm : IntervalIntegrable (fun u => u*x u) volume 0 1) :
    (∫ u in (0:ℝ)..1, (potential g (r-x u) + potential g (r+x u))/2) +
      T * (∫ u in (0:ℝ)..1, u*x u) ≤ ∫ u in (0:ℝ)..1, maximum g r T u := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hf (hm.const_mul T)]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hf.add (hm.const_mul T))
    ((maximum_continuous g hr hT).intervalIntegrable 0 1)
  intro u hu
  simpa only [mul_assoc] using le_maximum g T u (hx u hu).1 (hx u hu).2

theorem Certified.mean_le {g d v h p : ℕ} (s : Certified g d v h p)
    {J : Type*} [Fintype J] (w mean moment : J → ℝ)
    {r δ η : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hδ : 0 ≤ δ)
    (hm : (20/41)*r*(1-r) - δ ≤ ∑ j, w j * moment j)
    (hb : ∀ T : ℝ, 0 ≤ T → T ≤ 8 → ∀ j,
      mean j + T * moment j ≤
        (∫ u in (0:ℝ)..1, Joint.maximum g r T u) + η) :
    ∑ j, w j * mean j ≤ potential h r + (8*δ + η) := by
  obtain ⟨T,hT,hT',hi⟩ := s.integral_le hr hr'
  have hw' := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (hb T hT hT' j) (hw j))
  rw [← sum_mul, hs, one_mul] at hw'
  simp only [mul_add, sum_add_distrib, mul_left_comm (w _) T, ← mul_sum] at hw'
  linarith only [hw', hi, mul_le_mul_of_nonneg_left hm hT, mul_le_mul_of_nonneg_right hT' hδ]

theorem Certified.paired_mean_le {g d v h p : ℕ} (s : Certified g d v h p)
    {J : Type*} [Fintype J] (w mean : J → ℝ) (x : J → ℝ → ℝ)
    {r δ η : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (hδ : 0 ≤ δ)
    (hx : ∀ j, ∀ u ∈ Ioo (0:ℝ) 1, x j u ∈ Icc 0 r)
    (hf : ∀ j, IntervalIntegrable
      (fun u => (potential g (r-x j u) + potential g (r+x j u))/2) volume 0 1)
    (hi : ∀ j, IntervalIntegrable (fun u => u*x j u) volume 0 1)
    (hm : (20/41)*r*(1-r) - δ ≤ ∑ j, w j * (∫ u in (0:ℝ)..1, u*x j u))
    (hb : ∀ j, mean j ≤
      (∫ u in (0:ℝ)..1, (potential g (r-x j u) + potential g (r+x j u))/2) + η) :
    ∑ j, w j * mean j ≤ potential h r + (8*δ + η) := by
  apply s.mean_le w mean _ hr hr' hw hs hδ hm
  intro T hT _ j
  linarith only [hb j, paired_integral g hr hT (x j) (hx j) (hf j) (hi j)]

end EffectiveMackeyGleason.Joint
