import EffectiveMackeyGleason.MixedEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
namespace EMG.TightCharge.Pairing

open Real Set

theorem ray_mul_log (a t : ℝ) (ha : a ≠ 0) :
    L (a*t) = a * L t + a * t * log a := by
  by_cases ht : t = 0
  · simp [ht, L]
  unfold L
  rw [log_mul ha ht]
  ring

def raySlope : ℝ := 4 * log 4 - 10 * log 5 - 6 * log 6

/-- Collect proportional arguments before taking derivatives. -/
theorem ray_formula (x : ℝ) :
    excess x (5*x) = L 12 - 2 * L 2 + 12 * log 6 + raySlope * x -
      2 * L x + 8 * L (2-x) - 2 * L (12-5*x) := by
  unfold excess H cost
  rw [show 5*x-x = 4*x by ring, show 12-5*x-x = 6*(2-x) by ring,
    ray_mul_log 5 x (by norm_num), ray_mul_log 4 x (by norm_num),
    ray_mul_log 6 (2-x) (by norm_num)]
  unfold raySlope L
  ring

def rayDerivative (x : ℝ) :=
  raySlope - 2 * (log x + 1) - 8 * (log (2-x) + 1) + 10 * (log (12-5*x) + 1)

theorem ray_hasDerivAt (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    HasDerivAt (fun t => excess t (5*t)) (rayDerivative x) x := by
  have h₂ : 2-x ≠ 0 := by linarith
  have h₅ : 12-5*x ≠ 0 := by linarith
  have h := hasDerivAt_id' x
  have a := (hasDerivAt_mul_log h₂).comp x (h.const_sub 2)
  have b := (hasDerivAt_mul_log h₅).comp x ((h.const_mul 5).const_sub 12)
  have k := hasDerivAt_const x (L 12 - 2 * L 2 + 12 * log 6)
  simp_rw [ray_formula]
  convert ((((k.add (h.const_mul raySlope)).sub
    ((hasDerivAt_mul_log hx.ne').const_mul 2)).add
    (a.const_mul 8)).sub (b.const_mul 2)) using 1
  unfold rayDerivative
  ring

theorem ray_hasDerivAt_second (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    HasDerivAt rayDerivative (-2/x + 8/(2-x) - 50/(12-5*x)) x := by
  have h₂ : 2-x ≠ 0 := by linarith
  have h₅ : 12-5*x ≠ 0 := by linarith
  have h := hasDerivAt_id' x
  have a := ((h.const_sub 2).log h₂).add_const 1
  have b := (((h.const_mul 5).const_sub 12).log h₅).add_const 1
  have c := ((h.log hx.ne').add_const 1).const_mul 2
  convert (((c.const_sub raySlope).sub (a.const_mul 8)).add (b.const_mul 10)) using 1
  ring

theorem ray_concave : ConcaveOn ℝ (Icc 0 1) (fun x => excess x (5*x)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := rayDerivative) (f'' := fun x => -2/x + 8/(2-x) - 50/(12-5*x)) ?_ ?_ ?_ ?_
  · have hL : Continuous L := Real.continuous_mul_log
    apply Continuous.continuousOn
    unfold excess H cost
    fun_prop
  · rw [interior_Icc]
    exact fun x hx => (ray_hasDerivAt x hx.1 hx.2).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun x hx => (ray_hasDerivAt_second x hx.1 hx.2).hasDerivWithinAt
  · rw [interior_Icc]
    rintro x ⟨hx,hu⟩
    have h₂ : 0 < 2-x := by linarith
    have h₅ : 0 < 12-5*x := by linarith
    field_simp
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith

theorem concave_bound (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
    x * excess 1 5 ≤ excess x (5*x) := by
  have h₀ : excess 0 0 = 0 := by
    norm_num [excess, H, cost, L]
    ring
  have h := ray_concave.2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr hu) hx.le (sub_add_cancel 1 x)
  simpa [smul_eq_mul, h₀] using h

end EMG.TightCharge.Pairing
