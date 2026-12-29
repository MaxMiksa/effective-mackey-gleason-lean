import EffectiveMackeyGleason.MixedEntropy

noncomputable section
namespace EMG.TightCharge.Pairing

theorem large_orders (N : ℕ) : ∃ n : ℕ, N < n ∧
    ((n:ℝ)+1)*(12*n+1)*Real.exp (-((n:ℝ)/(8000*Real.exp 20))) ≤ 1/2 := by
  let d : ℝ := 8000 * Real.exp 20
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N:ℝ) (52*(3*d)^3))
  obtain ⟨hN,hsize⟩ := max_lt_iff.mp hn
  have h : N < n := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc : 2 * (((n:ℝ)+1)*(12*n+1)) ≤ Real.exp (n/d) := by
    calc
      _ ≤ 2 * ((2*(n:ℝ))*(13*n)) := by
        gcongr <;> linarith
      _ = 52*(n:ℝ)^2 := by ring
      _ ≤ ((n:ℝ)/(3*d))^3 := by
        rw [div_pow,le_div_iff₀ (by positivity)]
        calc
          _ = (n:ℝ)^2 * (52*(3*d)^3) := by ring
          _ ≤ (n:ℝ)^2 * n := mul_le_mul_of_nonneg_left hsize.le (sq_nonneg _)
          _ = (n:ℝ)^3 := by ring
      _ ≤ (Real.exp ((n:ℝ)/(3*d)))^3 := by
        gcongr
        linarith only [Real.add_one_le_exp ((n:ℝ)/(3*d))]
      _ = Real.exp (n/d) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
        ring
  refine ⟨n,h,?_⟩
  change ((n:ℝ)+1)*(12*n+1)*Real.exp (-(n/d)) ≤ 1/2
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hc]

end EMG.TightCharge.Pairing
