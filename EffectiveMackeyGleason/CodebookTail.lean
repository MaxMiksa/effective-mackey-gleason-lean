import EffectiveMackeyGleason.CodebookTable
import EffectiveMackeyGleason.CodebookGrid

noncomputable section
namespace EMG.Codebook
open Equiv
open EffectiveMackeyGleason.Matching (tail_offset)

theorem complete_blocks (σ : Perm (Fin 258)) (s : Signs 258) :
    (negative σ s).rank = 129 := by
  have t : (oriented σ s).trace.re = 0 := by
    rw [oriented_trace (by decide)]
    simp [show fixed 258 = 0 by decide]
  have u : ((negative σ s).rank:ℝ) = 129 := by
    rw [← EMG.Compression.projection_trace_rank (negative_star σ s) (negative_sq σ s)]
    norm_num [negative,Matrix.trace_smul,t]
  exact_mod_cast u

theorem remainder_fraction {n N : ℕ} (hN : 258 < N) (h : N < n) :
    ((n%258:ℕ):ℝ) / n ≤ 258 / (N:ℝ) ∧ 258 / (N:ℝ) < 1 := by
  have a : (258:ℝ) < N := by exact_mod_cast hN
  have b : (N:ℝ) < n := by exact_mod_cast h
  have c : ((n%258:ℕ):ℝ) ≤ 258 := by exact_mod_cast (show n%258 ≤ 258 by omega)
  exact ⟨(div_le_div_iff₀ (by linarith : (0:ℝ) < n) (by linarith : (0:ℝ) < N)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right c (show (0:ℝ) ≤ N by positivity)]),
    (div_lt_one (by linarith : (0:ℝ) < N)).mpr a⟩

/-- The contribution of the residual block and the squared bias in the
remaining blocks is at most three times the residual fraction. -/
theorem residual_cost {δ z m : ℝ} (hd : δ ≤ 1/2)
    (hz : |z| ≤ δ) (he : (1-δ)*m + z = 0) :
    δ + m^2 ≤ 3*δ := by
  have p := (abs_nonneg z).trans hz
  have t := tail_offset (by linarith : δ < 1) hz he
  have a : |m| ≤ 2*δ := t.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
  have b : |m| ≤ 1 := by linarith
  nlinarith [sq_abs m, mul_le_mul_of_nonneg_left b (abs_nonneg m)]

theorem residual_gain {δ z m V c d ε : ℝ} (hd : δ ≤ 1/2)
    (hz : |z| ≤ δ) (he : (1-δ)*m + z = 0)
    (hc : c ≤ V/41 + δ + m^2 + ε) (h : 4*d = V-c) :
    20/41 * V - (3*δ + ε)/2 ≤ 2*d :=
  angle_gain (by linarith [residual_cost hd hz he]) h

end EMG.Codebook
