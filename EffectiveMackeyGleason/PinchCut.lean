import EffectiveMackeyGleason.PinchGrid

noncomputable section
namespace EMG.Realize
open scoped Matrix.L2OpNorm

variable {n : ℕ} {p q r : Point n} {x : Space n}
  {μ : Space n → ℝ} {φ : Space n →L[ℝ] ℝ} {ε c E A : ℝ}

def blockOdd (p : Point n) (φ : Space n →L[ℝ] ℝ) : Space n →L[ℝ] ℝ :=
  (1/2 : ℝ) • (φ - φ.comp (flipAt p))

theorem blockOdd_bound (fit : ProjectionFit μ φ c) (s : Split p q r) (hx : Inside r x) :
    |(μ x - μ (flipAt p x)) / 2 - blockOdd p φ x| ≤ c := by
  have ha : |μ x - φ x| ≤ c := fit ⟨x, hx.1, hx.2.1⟩
  have hb : |μ (flipAt p x) - φ (flipAt p x)| ≤ c :=
    fit ⟨flipAt p x, (flip_supported s hx).1, (flip_supported s hx).2.1⟩
  simp only [blockOdd, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1, (abs_le.mp hb).2],
    by linarith only [(abs_le.mp ha).2, (abs_le.mp hb).1]⟩

theorem blockGrid_exists (fit : ProjectionFit μ φ c) (s : Split p q r) (hx : Inside r x)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : Peeling.Grid (BlockPoint p r), ‖G.mean - blockMean p x‖ ≤ δ ∧
      |(μ x + μ (flipAt p x)) / 2 - G.value μ| ≤ 2 * c + δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((‖φ‖ + 1) / δ)
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have ht := (div_lt_iff₀ hδ).mp hm
  have hm' : 0 < m := by exact_mod_cast hm0
  obtain ⟨ha, hb⟩ := blockGrid_bounds fit s hx hm'
  refine ⟨blockGrid s hx hm', ha.trans ?_, hb.trans (add_le_add le_rfl ?_)⟩
  · apply (div_le_iff₀ hm0).mpr
    linarith only [ht, norm_nonneg φ]
  · apply (div_le_iff₀ hm0).mpr
    linarith only [ht]

/-- An arbitrary split, with the actual global fitting error charged to the noise.
The fit is an input; this construction gives no dimension-independent bound on it. -/
def physicalCut_of_fit (add : Additive μ ε) (fit : ProjectionFit μ φ c)
    (hE : 1 ≤ E) (hA : 2 ≤ A) (s : Split p q r) :
    PhysicalCut p q r μ (max ε c) E A := by
  have hc : 0 ≤ max ε c := fit.nonneg.trans (le_max_right _ _)
  refine ⟨⟨BlockPoint p r, ⟨inside_zero r, by simp⟩,
    blockPieces add (le_max_left ε c) s, blockMean p, blockOdd p φ, flipAt p,
    ?_, ?_⟩, fun _ hx => block_recover s hx, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro x hx
    exact (blockOdd_bound fit s hx).trans ((le_max_right ε c).trans
      (le_mul_of_one_le_left hc hE))
  · intro x hx δ hδ
    obtain ⟨G, ha, hb⟩ := blockGrid_exists fit s hx δ hδ
    exact ⟨G, ha, hb.trans (add_le_add (mul_le_mul hA (le_max_right ε c) fit.nonneg
      (by linarith only [hA])) le_rfl)⟩

end EMG.Realize
