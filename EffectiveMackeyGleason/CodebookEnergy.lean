import EffectiveMackeyGleason.CodebookUniform

noncomputable section
namespace EMG.Codebook
open Finset Equiv Matrix
open EffectiveMackeyGleason.Matching (Mat cell cell_mul cell_trace tr sign sign_average weight)
variable {n : ℕ}

def energy (y : Mat n) (i j : Fin n) := ‖y i j‖ ^ 2
def diagTotal (y : Mat n) := ∑ i, energy y i i

theorem energy_nonneg (y : Mat n) : 0 ≤ off (energy y) := by
  apply sub_nonneg.mpr
  exact sum_le_sum fun i _ => single_le_sum (f := energy y i)
    (fun j _ => sq_nonneg _) (mem_univ i)

theorem diag_nonneg (y : Mat n) : 0 ≤ diagTotal y :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem scalar_bound (hn : 124 ≤ n) {D O : ℝ} (hd : 0 ≤ D) (ho : 0 ≤ O) :
    (fixed n:ℝ) * (D/n) + ((n:ℝ) + fixed n * (fixed n:ℝ)) *
      (O / (n * ((n:ℝ)-1))) ≤ (D+O)/41 := by
  have a : (124:ℝ) ≤ n := by exact_mod_cast hn
  have b : (fixed n:ℝ) ≤ 3 := by exact_mod_cast fixed_le n
  have p : (0:ℝ) < n := by linarith
  have q : 0 < (n:ℝ)-1 := by linarith
  have u := (max_le_iff.mp (survival hn (fixed_le n))).1
  have v : ((n:ℝ) + fixed n * (fixed n:ℝ)) / (n * ((n:ℝ)-1)) ≤ 1/41 := by
    rw [div_le_div_iff₀ (mul_pos p q) (by norm_num)]
    nlinarith [show (0:ℝ) ≤ fixed n by positivity]
  have t := add_le_add (mul_le_mul_of_nonneg_right u hd) (mul_le_mul_of_nonneg_right v ho)
  exact le_trans (le_of_eq (by ring)) (t.trans_eq (by ring))

theorem off_centered (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    off (fun i j => a i * a j) ≤ 0 := by
  simp only [off,← mul_sum,ha,mul_zero,sum_const_zero,zero_sub,neg_nonpos]
  exact sum_nonneg fun i _ => mul_self_nonneg _

theorem mean_energy (hn : 124 ≤ n) (y : Mat n) {i j : Fin n} (e : i ≠ j) :
    avg (fun σ : Perm (Fin n) => energy y (σ i) (σ j)) =
      off (energy y) / (n * ((n:ℝ)-1)) := by
  have a : (124:ℝ) ≤ n := by exact_mod_cast hn
  rw [eq_div_iff (mul_ne_zero (by linarith) (by linarith)),mul_comm]
  exact uniform_two _ e

end EMG.Codebook
