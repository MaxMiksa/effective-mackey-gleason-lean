import EffectiveMackeyGleason.MixedBudget
import EffectiveMackeyGleason.MixedBinomial
import EffectiveMackeyGleason.MixedConcave
import EffectiveMackeyGleason.MixedDecay
import EffectiveMackeyGleason.MixedEndpoint
import EffectiveMackeyGleason.MixedMonotone
import EffectiveMackeyGleason.MixedSaddle

noncomputable section
namespace EMG.TightCharge
open Finset Pairing

/-- Uniform entropy surplus at every feasible cut, without a limiting argument. -/
theorem entropy_surplus (x y : ℝ) (hx : 0 < x) (hu : x ≤ 1)
    (hl : 5*x ≤ y) (hr : y ≤ 7*x) : x/1000 ≤ excess x y := by
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left endpoint_bound hx.le).trans
    ((concave_bound x hx hu).trans (symmetric_bound x y hx hu hl hr))

/-- Exact cut probabilities are controlled at all orders satisfying the
displayed exponential threshold. Small cuts are paid for separately. -/
theorem pairing_exists (n : ℕ)
    (ht : ((n:ℝ)+1)*(12*n+1)*Real.exp (-((n:ℝ)/(8000*Real.exp 20))) ≤ 1/2) :
    Nonempty (Mixed n) := by
  apply uniform_budget n ht
  intro j d hj hjn hd he h
  have hn : 0 < n := by omega
  have pos : (0 : ℝ) < n := by positivity
  have hx : 0 < (j:ℝ)/n := by positivity
  have hu : (j:ℝ)/n ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hjn)
  have hl : 5*((j:ℝ)/n) ≤ (d:ℝ)/n := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd) pos.le
  have hr : (d:ℝ)/n ≤ 7*((j:ℝ)/n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast he) pos.le
  have hp : 0 < ((2*n).choose j : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : j ≤ 2*n)
  have b := (choose_entropy n 2 j hn hj (by omega)).1
  have c := (choose_entropy n 12 d hn (by omega) (by omega)).2
  norm_num only [Nat.cast_ofNat] at b c
  have v := cut_budget pos h (entropy_surplus _ _ hx hu hl hr)
    (failure_exp n j d hj hjn hd he) b hp c
  rw [← mul_div_assoc] at v
  exact (le_div_iff₀ hp).mp v

/-- Arbitrarily large mixed five- and seven-valent graphs with unit cut expansion. -/
theorem family : Family := by
  intro N
  obtain ⟨n,hn,ht⟩ := large_orders N
  exact ⟨n,hn,pairing_exists n ht⟩

end EMG.TightCharge
