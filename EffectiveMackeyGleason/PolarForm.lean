import EffectiveMackeyGleason.FinitePlane

noncomputable section
namespace EMG.FinitePlane
open Operator
open scoped Matrix.L2OpNorm
variable {n : ℕ}

/-- Expand a complex scalar in the underlying real vector space. -/
theorem polar_smul (z : ℂ) (x : Vec n) :
    z • x = z.re • x + z.im • (Complex.I • x) := by
  ext i : 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
    ← mul_assoc, ← add_mul, Complex.re_add_im]

/-- Averaging over multiplication by `I` moves a conjugated scalar
from the first argument to the second without conjugation. -/
theorem polar_transfer (T : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ) (z : ℂ) (x y : Vec n) :
    T (star z • x) y + T (Complex.I • (star z • x)) (Complex.I • y) =
      T x (z • y) + T (Complex.I • x) (Complex.I • (z • y)) := by
  rw [smul_smul, smul_smul, polar_smul (star z), polar_smul (Complex.I * star z),
    polar_smul z, polar_smul (Complex.I * z)]
  simp only [Complex.star_def, Complex.I_mul_re, Complex.I_mul_im,
    Complex.conj_re, Complex.conj_im, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

theorem polar_sum (T : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ) (x : Vec n) :
    (∑ j, (T (star (x j) • x) (EuclideanSpace.single j 1) +
      T (Complex.I • (star (x j) • x)) (Complex.I • EuclideanSpace.single j 1))) =
      T x x + T (Complex.I • x) (Complex.I • x) := by
  have hx : (∑ j, x j • EuclideanSpace.single j (1 : ℂ)) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr x
  simp only [polar_transfer, Finset.sum_add_distrib, ← map_sum, ← Finset.smul_sum, hx]

/-- The column indexed by `j`, viewed as a real linear function of the matrix. -/
def polarColumn (j : Fin n) : Mat n →ₗ[ℝ] Vec n where
  toFun A := fun i => A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem polarColumn_ray (x : Vec n) (j : Fin n) :
    polarColumn j (ray x) = star (x j) • x := by
  ext i : 1
  change x i * star (x j) = star (x j) * x i
  exact mul_comm _ _

/-- Contract the columns against the coordinate vectors and their rotations. -/
def polarFunctional (T : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ) : Mat n →ₗ[ℝ] ℝ where
  toFun A := (∑ j, (T (polarColumn j A) (EuclideanSpace.single j 1) +
    T (Complex.I • polarColumn j A) (Complex.I • EuclideanSpace.single j 1))) / 2
  map_add' A B := by
    simp only [map_add, smul_add, LinearMap.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' r A := by
    simp only [map_smul, smul_comm Complex.I r, LinearMap.smul_apply,
      RingHom.id_apply, smul_eq_mul, ← mul_add, ← Finset.mul_sum]
    ring

theorem polarFunctional_ray (T : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ) (x : Vec n) :
    polarFunctional T (ray x) =
      (T x x + T (Complex.I • x) (Complex.I • x)) / 2 := by
  simp only [polarFunctional, LinearMap.coe_mk, AddHom.coe_mk, polarColumn_ray, polar_sum]

/-- The phase average of a real quadratic form is represented by a continuous
real linear functional on self-adjoint matrices. -/
theorem represent {n : ℕ} (T : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ) :
    ∃ φ : sa (Mat n) →L[ℝ] ℝ, ∀ x : Vec n,
      φ (form x) = (T x x + T (Complex.I • x) (Complex.I • x)) / 2 := by
  refine ⟨LinearMap.toContinuousLinearMap
    ((polarFunctional T).comp (sa (Mat n)).subtype), ?_⟩
  intro x
  exact polarFunctional_ray T x

end EMG.FinitePlane
