import EffectiveMackeyGleason.PinchSpectral
import EffectiveMackeyGleason.PinchBlocks
import EffectiveMackeyGleason.RealizeMesh

noncomputable section
namespace EMG.Realize
open OddFit
open scoped Matrix.L2OpNorm

variable {n m : ℕ} {p q r : Point n} {x : Space n}
  {μ : Space n → ℝ} {φ : Space n →L[ℝ] ℝ} {c : ℝ}

theorem blockMean_star (s : Split p q r) (hx : Inside r x) :
    (blockMean p x).IsHermitian := by
  change star (blockMean p x) = blockMean p x
  rw [blockMean_apply, star_smul, star_trivial, star_add,
    show star x = x from hx.1, show star (flipAt p x) = flipAt p x from (flip_supported s hx).1]

/-- The thresholds start at 1/m, so the zero eigenspace contributes no projection. -/
theorem block_level (s : Split p q r) (hx : Inside r x) (k : Fin m) :
    BlockPoint p r (level (blockMean_star s hx) k).val := by
  let h := blockMean_star s hx
  let g : ℝ → ℝ := fun t => threshold t k
  have hg : g 0 = 0 := by
    have hm : 0 < m := Nat.zero_lt_of_lt k.isLt
    have ht : 0 < ((k.val : ℝ) + 1) / m := by positivity
    exact if_neg (not_le.mpr ht)
  refine ⟨⟨(level h k).property.1, (level h k).property.2, ?_⟩, ?_⟩
  · apply calc_supported h.eigenvectorUnitary h.eigenvalues g hg r.val
    rw [spectral_rep]
    exact blockMean_supported s hx
  · apply calc_commutes h.eigenvectorUnitary h.eigenvalues g p.val
    rw [spectral_rep]
    exact blockMean_commutes p x

/-- The same normalized grid controls both the matrix and its measured value. -/
def blockGrid (s : Split p q r) (hx : Inside r x) (hm : 0 < m) :
    Peeling.Grid (BlockPoint p r) where
  count := m
  w _ := (m : ℝ)⁻¹
  y k := (level (blockMean_star s hx) k).val
  pos _ := by positivity
  total := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  mem := block_level s hx

theorem blockGrid_mean (s : Split p q r) (hx : Inside r x) (hm : 0 < m) :
    (blockGrid s hx hm).mean =
      mean (fun k : Fin m => (level (blockMean_star s hx) k).val) := by
  rw [mean, Finset.smul_sum]
  rfl

theorem blockGrid_value (s : Split p q r) (hx : Inside r x) (hm : 0 < m)
    (μ : Space n → ℝ) :
    (blockGrid s hx hm).value μ =
      mean (fun k : Fin m => μ (level (blockMean_star s hx) k).val) := by
  rw [mean, smul_eq_mul, Finset.mul_sum]
  rfl

/-- A fit is supplied on the actual matrix projections, not on arbitrary matrices. -/
def ProjectionFit (μ : Space n → ℝ) (φ : Space n →L[ℝ] ℝ) (c : ℝ) :=
  ∀ a : Point n, |μ a.val - φ a.val| ≤ c

theorem ProjectionFit.nonneg (h : ProjectionFit μ φ c) : 0 ≤ c :=
  (abs_nonneg _).trans (h (emptyPoint n))

theorem blockGrid_bounds (fit : ProjectionFit μ φ c) (s : Split p q r)
    (hx : Inside r x) (hm : 0 < m) :
    ‖(blockGrid s hx hm).mean - blockMean p x‖ ≤ 1 / (m : ℝ) ∧
    |(μ x + μ (flipAt p x)) / 2 - (blockGrid s hx hm).value μ| ≤
      2 * c + ‖φ‖ / (m : ℝ) := by
  let a : Point n := ⟨x, hx.1, hx.2.1⟩
  let b : Point n := ⟨flipAt p x, (flip_supported s hx).1, (flip_supported s hx).2.1⟩
  have he : blockMean p x + blockMean p x = a.val + b.val := blockMean_pair p x
  rw [blockGrid_mean, blockGrid_value]
  exact ⟨pair_mesh hm a b (blockMean_star s hx) he,
    even_estimate hm a b (blockMean_star s hx) he (fun t => μ t.val) φ le_rfl
      (fit a) (fit b) (fun _ => fit _)⟩

end EMG.Realize
