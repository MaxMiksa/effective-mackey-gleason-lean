import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
namespace EMG.RayField

open scoped Matrix.L2OpNorm ComplexConjugate

abbrev MatrixSpace := Matrix (Fin 3) (Fin 3) ℂ

variable {p K : MatrixSpace}

theorem reflection_unitary (hp : IsSelfAdjoint p) (h : p*p = p) :
    p+p-1 ∈ unitary MatrixSpace := by
  have s : star (p+p-1) = p+p-1 := by rw [star_sub,star_add,hp,star_one]
  have t : (p+p-1)*(p+p-1) = 1 := by
    simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,h]
    abel
  exact ⟨by rw [s,t],by rw [s,t]⟩

theorem bracket_bound (hp : IsSelfAdjoint p) (h : p*p = p)
    (hu : K ∈ unitary MatrixSpace) : ‖K*p-p*K‖ ≤ 1 := by
  let A := p+p-1
  have ha : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary (reflection_unitary hp h)
  have hk := CStarRing.norm_of_mem_unitary hu
  have eq : K*A-A*K = (2:ℝ) • (K*p-p*K) := by
    simp only [A,mul_sub,sub_mul,mul_add,add_mul,mul_one,one_mul,two_smul]
    abel
  have b := (norm_sub_le (K*A) (A*K)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  rw [eq,norm_smul,ha,hk,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at b
  linarith

def turn (K : MatrixSpace) (a b : ℝ) := (a:ℂ) • (1:MatrixSpace) + (b:ℂ) • K

theorem turn_unitary (hs : star K = -K) (hk : K*K = -1)
    {a b : ℝ} (hab : a^2+b^2 = 1) : turn K a b ∈ unitary MatrixSpace := by
  have e : (a:ℂ)*a+(b:ℂ)*b = 1 := by
    exact_mod_cast (show a*a+b*b = 1 by linarith)
  have aux : ((a:ℂ)*a) • (1:MatrixSpace) + ((b:ℂ)*b) • (1:MatrixSpace) = 1 := by
    rw [← add_smul,e,one_smul]
  constructor <;>
    simp only [turn,star_add,star_smul,Complex.star_def,Complex.conj_ofReal,star_one,hs,
      add_mul,mul_add,smul_mul_assoc,mul_smul_comm,neg_mul,mul_neg,one_mul,mul_one,hk,
      smul_add,smul_neg,neg_neg,smul_smul,mul_comm (b:ℂ) (a:ℂ)] <;>
    exact (by abel : _ = ((a:ℂ)*a) • (1:MatrixSpace) + ((b:ℂ)*b) • (1:MatrixSpace)).trans aux

theorem displacement (hp : IsSelfAdjoint p) (h : p*p = p)
    (hu : K ∈ unitary MatrixSpace) {a b : ℝ} (u : turn K a b ∈ unitary MatrixSpace) :
    ‖turn K a b * p * star (turn K a b) - p‖ ≤ |b| := by
  let U := turn K a b
  have eq : U*p*star U-p = ((b:ℂ) • (K*p-p*K))*star U := by
    have c : U*p-p*U = (b:ℂ) • (K*p-p*K) := by
      simp only [U,turn,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
        one_mul,mul_one,smul_sub]
      abel
    rw [← c,sub_mul,mul_assoc p,show U*star U = 1 from u.2,mul_one]
  rw [eq]
  apply (norm_mul_le _ _).trans
  rw [norm_star,show ‖U‖ = 1 from CStarRing.norm_of_mem_unitary u,mul_one,
    norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (bracket_bound hp h hu)

theorem imaginary_symmetry {A : MatrixSpace} (hs : star A = A) (ha : A*A = 1) :
    star (Complex.I • A) = -(Complex.I • A) ∧
    (Complex.I • A)*(Complex.I • A) = -1 := by
  constructor
  · rw [star_smul,Complex.star_def,Complex.conj_I,hs,neg_smul]
  · rw [smul_mul_assoc,mul_smul_comm,ha,smul_smul,Complex.I_mul_I,neg_one_smul]

theorem conjugate_ray {U : MatrixSpace} (hu : U ∈ unitary MatrixSpace)
    (h : IsSelfAdjoint p ∧ p*p = p ∧ Matrix.trace p = 1) :
    IsSelfAdjoint (U*p*star U) ∧ (U*p*star U)*(U*p*star U) = U*p*star U ∧
    Matrix.trace (U*p*star U) = 1 := by
  have e : star U * U = 1 := hu.1
  refine ⟨?_,?_,?_⟩
  · change star _ = _
    rw [star_mul,star_star,star_mul,h.1,mul_assoc]
  · rw [← mul_assoc,← mul_assoc, mul_assoc (U*p) (star U) U,e,mul_one,
      mul_assoc U p p,h.2.1]
  · rw [Matrix.trace_mul_comm,← mul_assoc,e,one_mul,h.2.2]

theorem fixed_ray_unique {p q : MatrixSpace}
    (hp : IsSelfAdjoint p ∧ p*p = p ∧ Matrix.trace p = 1)
    (hq : IsSelfAdjoint q ∧ q*q = q ∧ Matrix.trace q = 1)
    (fix : p*q = q) : (p-q)*(p-q) = p-q ∧ Matrix.trace (p-q) = 0 := by
  have g := congrArg star fix
  rw [star_mul,hq.1,hp.1] at g
  rw [sub_mul,mul_sub,mul_sub,hp.2.1,fix,g,hq.2.1,sub_self,sub_zero,
    Matrix.trace_sub,hp.2.2,hq.2.2,sub_self]
  exact ⟨rfl,rfl⟩

end EMG.RayField
