import Mathlib.Tactic

namespace EMG.Codebook
open Finset

def fixed (n : ℕ) := min (n % 6) (6 - n % 6)

theorem fixed_le (n : ℕ) : fixed n ≤ 3 := by unfold fixed; omega

theorem ranks {n : ℕ} (hn : 124 ≤ n) :
    let l := fixed n
    2 * ((n-l)/2) + l = n ∧
    ((n-l)/2 % 3 = 0 ∨ (n+l)/2 % 3 = 0) ∧
    (n+l)/2 ≤ 3 * (n/5) ∧ n/2 ≤ 4 * (n/4) := by
  dsimp [fixed]
  omega

theorem signed_rank {n : ℕ} (hn : 124 ≤ n) :
    ∃ r : ℕ, (3*r = (n-fixed n)/2 ∨ 3*r = (n+fixed n)/2) ∧ r ≤ n/5 := by
  obtain ⟨_,h,h',_⟩ := ranks hn
  rcases h with h | h
  · exact ⟨(n-fixed n)/2/3, Or.inl (by omega), by omega⟩
  · exact ⟨(n+fixed n)/2/3, Or.inr (by omega), by omega⟩

theorem block_ranks (n : ℕ) :
    258 * (n/258) + n%258 = n ∧ n%258 < 258 ∧
    129 * (n/258) = 3 * (43 * (n/258)) ∧ 43 * (n/258) ≤ n/5 := by omega

/-- Uniform bounds for fixed coordinates, matched pairs, and pairs of
distinct fixed coordinates. -/
theorem survival {n l : ℕ} (hn : 124 ≤ n) (hl : l ≤ 3) :
    max ((l:ℝ) / n) (1 / ((n:ℝ)-1) + (l:ℝ) * (l-1) / (n * ((n:ℝ)-1))) ≤ 1/41 := by
  have a : (124:ℝ) ≤ n := by exact_mod_cast hn
  have b : (l:ℝ) ≤ 3 := by exact_mod_cast hl
  have p : (0:ℝ) < n := by linarith
  have q : 0 < (n:ℝ)-1 := by linarith
  apply max_le
  · rw [div_le_div_iff₀ p (by norm_num)]
    linarith
  · have c : (l:ℝ) * (l-1) ≤ 6 := by nlinarith [show (0:ℝ) ≤ l by positivity]
    field_simp
    rw [div_le_div_iff₀ (mul_pos p q) (by norm_num)]
    nlinarith

theorem matching_energy {n : ℕ} (hn : 124 ≤ n) {D O ε c : ℝ}
    (hd : 0 ≤ D) (ho : 0 ≤ O)
    (hc : c ≤ (fixed n:ℝ) / n * D +
      (1 / ((n:ℝ)-1) + (fixed n:ℝ) * (fixed n-1:ℝ) / (n * ((n:ℝ)-1))) * O + ε) :
    c ≤ (D+O)/41 + ε := by
  obtain ⟨a,b⟩ := max_le_iff.mp (survival hn (fixed_le n))
  linarith [mul_le_mul_of_nonneg_right a hd, mul_le_mul_of_nonneg_right b ho]

theorem angle_gain {v c d ε : ℝ} (hc : c ≤ v/41 + ε) (hd : 4*d = v-c) :
    20/41*v - ε/2 ≤ 2*d := by linarith

end EMG.Codebook
