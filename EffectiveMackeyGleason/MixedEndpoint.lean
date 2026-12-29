import EffectiveMackeyGleason.MixedEntropy

noncomputable section
namespace EMG.TightCharge.Pairing

theorem endpoint_log_ratio :
    excess 1 5 = 2 * Real.log ((12 : ℝ)^8 * 210 / 300125^2) := by
  have h : (12 : ℝ)^8 * 210 / 300125^2 =
      12^6 * 4^2 * 6^3 / (5^5 * 7^7 * 2^2) := by norm_num
  rw [h, Real.log_div (by norm_num) (by norm_num)]
  unfold excess H cost L
  simp only [Real.log_mul (by norm_num : (12 : ℝ)^6 * 4^2 ≠ 0) (by norm_num : (6 : ℝ)^3 ≠ 0),
    Real.log_mul (by norm_num : (12 : ℝ)^6 ≠ 0) (by norm_num : (4 : ℝ)^2 ≠ 0),
    Real.log_mul (by norm_num : (5 : ℝ)^5 * 7^7 ≠ 0) (by norm_num : (2 : ℝ)^2 ≠ 0),
    Real.log_mul (by norm_num : (5 : ℝ)^5 ≠ 0) (by norm_num : (7 : ℝ)^7 ≠ 0),
    Real.log_pow]
  norm_num
  ring

theorem endpoint_bound : (1 : ℝ) / 1000 ≤ excess 1 5 := by
  rw [endpoint_log_ratio]
  have h := Real.one_sub_inv_le_log_of_pos
    (by norm_num : 0 < (12 : ℝ)^8 * 210 / 300125^2)
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))

end EMG.TightCharge.Pairing
