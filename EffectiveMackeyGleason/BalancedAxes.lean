import EffectiveMackeyGleason.ComplexCharts

noncomputable section
namespace EMG.ComplexCharts

open scoped InnerProductSpace ComplexConjugate
open Real

def balancedMix (x y : Space) (c : ℂ) : Space :=
  ((√(1/2) : ℝ) : ℂ) • (x + c • y)

theorem balancedMix_unit {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x,y⟫_ℂ = 0) {c : ℂ} (hc : ‖c‖ = 1) : ‖balancedMix x y c‖ = 1 := by
  have h : ⟪x,c • y⟫_ℂ = 0 := by rw [inner_smul_right, hxy, mul_zero]
  have e : ‖balancedMix x y c‖ ^ 2 = 1 := by
    rw [balancedMix, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2),
      sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (c • y) h,
      norm_smul, hc, hx, hy]
    norm_num
  nlinarith [norm_nonneg (balancedMix x y c)]

theorem balancedMix_overlap (x y z : Space) (c : ℂ) :
    ‖⟪balancedMix x y c,z⟫_ℂ‖^2 = ‖⟪x,z⟫_ℂ + conj c * ⟪y,z⟫_ℂ‖^2 / 2 := by
  rw [balancedMix, inner_smul_left, Complex.conj_ofReal,
    inner_add_left, inner_smul_left, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  ring

theorem balanced_components (A B : ℂ) :
    ∃ a b : ℝ, a^2 + b^2 = ‖A‖^2 * ‖B‖^2 ∧
      ‖A + conj (1 : ℂ) * B‖^2 / 2 = (‖A‖^2 + ‖B‖^2)/2 + a ∧
      ‖A + conj (-1 : ℂ) * B‖^2 / 2 = (‖A‖^2 + ‖B‖^2)/2 - a ∧
      ‖A + conj Complex.I * B‖^2 / 2 = (‖A‖^2 + ‖B‖^2)/2 + b ∧
      ‖A + conj (-Complex.I) * B‖^2 / 2 = (‖A‖^2 + ‖B‖^2)/2 - b := by
  refine ⟨(conj A * B).re, (conj A * B).im, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- The four superpositions work simultaneously for every test vector. -/
theorem balanced_axes_of_orthogonal {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x,y⟫_ℂ = 0) :
    ∃ u v w t : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖t‖ = 1 ∧
      ∀ z : Space, ∃ a b : ℝ,
        a^2 + b^2 = ‖⟪x,z⟫_ℂ‖^2 * ‖⟪y,z⟫_ℂ‖^2 ∧
        ‖⟪u,z⟫_ℂ‖^2 = (‖⟪x,z⟫_ℂ‖^2 + ‖⟪y,z⟫_ℂ‖^2)/2 + a ∧
        ‖⟪v,z⟫_ℂ‖^2 = (‖⟪x,z⟫_ℂ‖^2 + ‖⟪y,z⟫_ℂ‖^2)/2 - a ∧
        ‖⟪w,z⟫_ℂ‖^2 = (‖⟪x,z⟫_ℂ‖^2 + ‖⟪y,z⟫_ℂ‖^2)/2 + b ∧
        ‖⟪t,z⟫_ℂ‖^2 = (‖⟪x,z⟫_ℂ‖^2 + ‖⟪y,z⟫_ℂ‖^2)/2 - b := by
  refine ⟨balancedMix x y 1, balancedMix x y (-1), balancedMix x y Complex.I,
    balancedMix x y (-Complex.I), balancedMix_unit hx hy hxy (by simp),
    balancedMix_unit hx hy hxy (by simp), balancedMix_unit hx hy hxy (by simp),
    balancedMix_unit hx hy hxy (by simp), ?_⟩
  intro z
  simp only [balancedMix_overlap]
  exact balanced_components _ _

theorem balanced_axes :
    ∃ x y u v w t : Space, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ‖w‖ = 1 ∧ ‖t‖ = 1 ∧ ⟪x,y⟫_ℂ = 0 ∧
      ∀ z : Space, ∃ a b : ℝ,
        a^2 + b^2 = ‖⟪x,z⟫_ℂ‖^2 * ‖⟪y,z⟫_ℂ‖^2 ∧
        ‖⟪u,z⟫_ℂ‖^2 = (‖⟪x,z⟫_ℂ‖^2 + ‖⟪y,z⟫_ℂ‖^2)/2 + a ∧
        ‖⟪v,z⟫_ℂ‖^2 = (‖⟪x,z⟫_ℂ‖^2 + ‖⟪y,z⟫_ℂ‖^2)/2 - a ∧
        ‖⟪w,z⟫_ℂ‖^2 = (‖⟪x,z⟫_ℂ‖^2 + ‖⟪y,z⟫_ℂ‖^2)/2 + b ∧
        ‖⟪t,z⟫_ℂ‖^2 = (‖⟪x,z⟫_ℂ‖^2 + ‖⟪y,z⟫_ℂ‖^2)/2 - b := by
  obtain ⟨x, hx, _, _⟩ := third 0 0
  obtain ⟨y, hy, hxy, _⟩ := third x x
  obtain ⟨u, v, w, t, hu, hv, hw, ht, h⟩ := balanced_axes_of_orthogonal hx hy hxy
  exact ⟨x, y, u, v, w, t, hx, hy, hu, hv, hw, ht, hxy, h⟩

end EMG.ComplexCharts
