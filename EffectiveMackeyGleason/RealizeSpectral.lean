import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

noncomputable section
namespace EMG.Realize
open Matrix Finset
open scoped Matrix.L2OpNorm

abbrev Space (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Point (n : ℕ) := {p : Space n // p.IsHermitian ∧ p * p = p}

variable {n : ℕ}

local instance : CStarAlgebra (Space n) where

def conjugate (u : unitary (Space n)) : Space n →⋆ₐ[ℂ] Space n where
  toFun x := u.val * x * star u.val
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp only [mul_add, add_mul]
  map_mul' x y := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (star u.val) u.val,
      unitary.coe_star_mul_self, mul_one, mul_assoc u.val x y]
  commutes' c := by
    rw [← Algebra.commutes, mul_assoc, ← unitary.coe_star, unitary.coe_mul_star_self, mul_one]
  map_star' x := by simp [mul_assoc]

def functional (u : unitary (Space n)) : (Fin n → ℂ) →⋆ₐ[ℂ] Space n :=
  (conjugate u).comp
    { diagonalAlgHom ℂ with map_star' := fun a => (diagonal_conjTranspose a).symm }

def calcReal (u : unitary (Space n)) : (Fin n → ℝ) →ₗ[ℝ] Space n where
  toFun f := functional u (fun i => (f i : ℂ))
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext i
    simp
  map_smul' c f := by
    change functional u _ = c • functional u _
    rw [← IsScalarTower.algebraMap_smul ℂ c (functional u _), ← map_smul]
    congr 1
    funext i
    simp

theorem calc_norm (u : unitary (Space n)) (f : Fin n → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, |f i| ≤ b) : ‖calcReal u f‖ ≤ b := by
  refine (NonUnitalStarAlgHom.norm_apply_le (functional u) (fun i : Fin n => (f i : ℂ))).trans ?_
  exact (pi_norm_le_iff_of_nonneg hb).mpr fun i => by simpa using h i

theorem calc_trace (u : unitary (Space n)) (f : Fin n → ℝ) :
    (calcReal u f).trace.re = ∑ i, f i := by
  change (u.val * diagonal (fun i => (f i : ℂ)) * star u.val).trace.re = _
  rw [trace_mul_comm, ← Matrix.mul_assoc, unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp

def indicator (u : unitary (Space n)) (f : Fin n → ℝ)
    (h : ∀ i, f i = 0 ∨ f i = 1) : Point n := by
  refine ⟨calcReal u f, ?_, ?_⟩
  · change star (functional u (fun i => (f i : ℂ))) = _
    rw [← map_star]
    change functional u _ = functional u (fun i => (f i : ℂ))
    congr 1
    funext i
    simp
  · change functional u (fun i => (f i : ℂ)) * functional u _ = functional u _
    rw [← map_mul]
    congr 1
    funext i
    rcases h i with e|e <;> simp [e]

theorem spectral_rep {x : Space n} (hx : x.IsHermitian) :
    calcReal hx.eigenvectorUnitary hx.eigenvalues = x :=
  hx.spectral_theorem.symm

def normalizedTrace (n : ℕ) : Space n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x.trace.re / Fintype.card (Fin n)
      map_add' := by intros; simp [add_div]
      map_smul' := by intros; simp [trace_smul, mul_div_assoc] }

def reflect (u : unitary (Space n)) (p : Point n) : Point n := by
  refine ⟨conjugate u p.val, ?_, ?_⟩
  · change star (conjugate u p.val) = _
    rw [← map_star, show star p.val = p.val from p.property.1]
  · rw [← map_mul, p.property.2]

def compress (u : unitary (Space n)) : Space n →L[ℝ] Space n :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ (Space n) +
    ((conjugate u).toAlgHom.toLinearMap.restrictScalars ℝ).toContinuousLinearMap)

theorem compress_apply (u : unitary (Space n)) (x : Space n) :
    compress u x = (1/2 : ℝ) • (x + conjugate u x) := rfl

theorem compress_norm (u : unitary (Space n)) : ‖compress u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [compress_apply,norm_smul,Real.norm_of_nonneg (by norm_num),one_mul]
  linarith only [norm_add_le x (conjugate u x), NonUnitalStarAlgHom.norm_apply_le (conjugate u) x]

end EMG.Realize
