import EffectiveMackeyGleason.MixedEntropy
import EffectiveMackeyGleason.MixedWeights

noncomputable section
namespace EMG.TightCharge.Pairing

open Finset

/-- The two weights realize the prescribed densities of full and split pairs. -/
theorem saddle_weights {x y : ℝ} (hx : 0 < x) (hu : x ≤ 1)
    (hl : 5*x ≤ y) (hr : y ≤ 7*x) :
    ∃ z t : ℝ, 0 < z ∧ 0 < t ∧ t ≤ 1 ∧
      z^2 = (y-x)/(12-y-x) ∧ z*t = x/(12-y-x) := by
  have ha : 0 < y-x := by linarith
  have hb : 0 < 12-y-x := by linarith
  let z := Real.sqrt ((y-x)/(12-y-x))
  let t := x / Real.sqrt ((y-x)*(12-y-x))
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos ha hb)
  have ht : 0 < t := div_pos hx (Real.sqrt_pos.mpr (mul_pos ha hb))
  refine ⟨z, t, hz, ht, ?_, Real.sq_sqrt (div_pos ha hb).le, ?_⟩
  · apply (div_le_one (Real.sqrt_pos.mpr (mul_pos ha hb))).mpr
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hx.le ha.le
  · have eq : Real.sqrt ((y-x)*(12-y-x)) = z * (12-y-x) := by
      have hs : z^2 = (y-x)/(12-y-x) := Real.sq_sqrt (div_pos ha hb).le
      have h : (z * (12-y-x))^2 = (y-x)*(12-y-x) := by
        rw [mul_pow, hs]
        field_simp
        ring
      exact (congrArg Real.sqrt h.symm).trans (Real.sqrt_sq (mul_pos hz hb).le)
    unfold t
    rw [eq]
    field_simp
    ring

/-- At the saddle the logarithmic generating function equals the entropy cost
after subtracting the logarithmic weights of the two constraints. -/
theorem saddle_cost {x y z t : ℝ} (hx : 0 < x) (ha : 0 < y-x)
    (hb : 0 < 12-y-x) (hz : 0 < z) (ht : 0 < t)
    (hs : z^2 = (y-x)/(12-y-x)) (hp : z*t = x/(12-y-x)) :
    6 * Real.log (1 + 2*z*t + z^2) =
      cost x y + y * Real.log z + x * Real.log t := by
  have hw : 1 + 2*z*t + z^2 = 12/(12-y-x) := by
    rw [mul_assoc, hp, hs]
    field_simp
    ring
  have h₁ := congrArg Real.log hs
  rw [Real.log_pow, Real.log_div ha.ne' hb.ne'] at h₁
  norm_num at h₁
  have h₂ := congrArg Real.log hp
  rw [Real.log_mul hz.ne' ht.ne', Real.log_div hx.ne' hb.ne'] at h₂
  rw [hw, Real.log_div (by norm_num) hb.ne']
  unfold cost L
  linear_combination (x-y)/2 * h₁ - x * h₂

theorem saddle_power {n j d : ℕ} {x y z t : ℝ}
    (hx : (n : ℝ)*x = j) (hy : (n : ℝ)*y = d)
    (hz : 0 < z) (ht : 0 < t)
    (h : 6 * Real.log (1 + 2*z*t + z^2) =
      cost x y + y * Real.log z + x * Real.log t) :
    (1 + 2*z*t + z^2)^(6*n) = Real.exp ((n : ℝ)*cost x y) * (z^d*t^j) := by
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  rw [← hx, ← hy]
  linear_combination (n : ℝ) * h

theorem failure_exp (n j d : ℕ) (hj : 0 < j) (hn : j ≤ n) (hl : 5*j ≤ d) (hr : d ≤ 7*j) :
    (#(failures n d j) : ℝ) ≤ Real.exp ((n:ℝ)*cost ((j:ℝ)/n) ((d:ℝ)/n)) := by
  have hn' : 0 < n := hj.trans_le hn
  have hnR : 0 < (n : ℝ) := by positivity
  let x := (j : ℝ)/n
  let y := (d : ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hn)
  have hl' : 5*x ≤ y := by
    unfold x y
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl) hnR.le
  have hr' : y ≤ 7*x := by
    unfold x y
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr) hnR.le
  obtain ⟨z,t,hz,ht,ht',hs,hp⟩ := saddle_weights hx hu hl' hr'
  have hc := saddle_cost hx (by linarith : 0 < y-x) (by linarith) hz ht hs hp
  have hx' : (n : ℝ)*x = j := mul_div_cancel₀ _ hnR.ne'
  have hy' : (n : ℝ)*y = d := mul_div_cancel₀ _ hnR.ne'
  apply le_of_mul_le_mul_right _ (show 0 < z^d*t^j by positivity)
  calc
    _ ≤ (#(failures n d j) : ℝ) * (z^d*t^(j-1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) (by positivity)
    _ ≤ _ := (failure_estimate n d j hz.le ht.le ht').trans_eq
      (saddle_power hx' hy' hz ht hc)

end EMG.TightCharge.Pairing
