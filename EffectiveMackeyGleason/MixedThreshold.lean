import EffectiveMackeyGleason.MixedBounds
import EffectiveMackeyGleason.MixedSmall

noncomputable section
namespace EMG.TightCharge.Pairing
open Finset

theorem geometric_budget (n : ℕ) :
    (∑ j ∈ range (n+1), if j = 0 then (0 : ℝ) else (1/4 : ℝ)^j) ≤ 1/3 := by
  have h : (∑ j ∈ range (n+1), if j = 0 then (0 : ℝ) else (1/4 : ℝ)^j) =
      (∑ j ∈ range (n+1), (1/4 : ℝ)^j) - 1 := by
    rw [sum_range_succ', sum_range_succ']
    simp
  rw [h]
  linarith [geom_sum_mul (1/4 : ℝ) (n+1), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) (n+1)]

theorem large_cuts_suffice (n : ℕ) (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j)
    (total : (∑ j ∈ range (n+1), ((2*n).choose j : ℝ) * u j) ≤ 1/2)
    (bound : ∀ j d : ℕ, 0 < j → j ≤ n → 5*j ≤ d → d ≤ 7*j →
      1/4 < Real.exp 20 * ((j : ℝ)/n) →
      (#(failures n d j) : ℝ) ≤ ((12*n).choose d : ℝ) * u j) :
    Nonempty (Mixed n) := by
  let v := fun j : ℕ => if j = 0 then (0 : ℝ) else
    if Real.exp 20 * ((j : ℝ)/n) ≤ 1/4 then Real.exp (18*j) * ((j : ℝ)/n)^(2*j) else 0
  apply scalar_bound (fun j => u j + v j) (by simpa [v] using hu 0)
  · simp only [mul_add, sum_add_distrib]
    have hv : (∑ j ∈ range (n+1), ((2*n).choose j : ℝ) * v j) ≤ 1/3 := by
      apply le_trans _ (geometric_budget n)
      apply sum_le_sum
      intro j hj
      by_cases hz : j = 0
      · simp [v,hz]
      simp only [v, if_neg hz]
      split
      next h => exact (small_mass n j (Nat.pos_of_ne_zero hz)
        (Nat.le_of_lt_succ (mem_range.mp hj))).trans (pow_le_pow_left₀ (by positivity) h _)
      next => rw [mul_zero]; positivity
    linarith
  · intro j d hj hn hd he
    rw [mul_add]
    simp only [v, if_neg hj.ne']
    split
    next => exact (small_cut n d j hj hn hd he).trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hu j)))
    next h =>
      rw [mul_zero, add_zero]
      exact bound j d hj hn hd he (lt_of_not_ge h)

end EMG.TightCharge.Pairing
