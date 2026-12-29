import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset Matrix ComplexConjugate

noncomputable section
namespace EMG.Flat

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ

def FlatUnitary (U : Mat I) : Prop :=
  U * Uᴴ = 1 ∧ ∀ i j, U i j * conj (U i j) = (Fintype.card I : ℂ)⁻¹

theorem character {n : ℕ} {ζ : ℂ} (hn : n ≠ 0) (hz : IsPrimitiveRoot ζ n)
    (i j : Fin n) :
    ∑ k : Fin n, (ζ ^ i.val * conj (ζ ^ j.val)) ^ k.val =
      if i = j then (n:ℂ) else 0 := by
  have norm (l : Fin n) : ζ ^ l.val * conj (ζ ^ l.val) = 1 := by
    rw [Complex.mul_conj',norm_pow,hz.norm'_eq_one hn]
    simp
  split
  · rename_i h
    rw [h,norm]
    simp
  · rename_i ne
    have h : ζ ^ i.val * conj (ζ ^ j.val) ≠ 1 := by
      intro e
      have b : conj (ζ ^ j.val) ≠ 0 := by
        intro a
        have k := norm j
        rw [a,mul_zero] at k
        exact zero_ne_one k
      exact ne (Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ b (e.trans (norm j).symm))))
    rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ i.val * conj (ζ ^ j.val)) ^ k),
      geom_sum_eq h,mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm i.val,mul_comm j.val,
      pow_mul,pow_mul,hz.pow_eq_one]
    simp

theorem exists_flat (I : Type*) [Fintype I] [DecidableEq I] (hn : Fintype.card I ≠ 0) :
    ∃ U : Mat I, FlatUnitary U := by
  let n := Fintype.card I
  let ζ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  let e := Fintype.equivFin I
  let r := (Real.sqrt (n:ℝ) : ℂ)⁻¹
  have hr : r * conj r = (n:ℂ)⁻¹ := by
    simp only [r,map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  let U : Mat I := Matrix.of fun i j => r * (ζ ^ (e i).val) ^ (e j).val
  have prod (i j k : I) : U i k * conj (U j k) =
      (n:ℂ)⁻¹ * (ζ ^ (e i).val * conj (ζ ^ (e j).val)) ^ (e k).val := by
    simp only [U,of_apply,map_mul,map_pow,mul_pow,← hr]
    ring
  refine ⟨U,?_,?_⟩
  · ext i j
    change (∑ k, U i k * conj (U j k)) = _
    simp only [prod,← mul_sum]
    rw [Equiv.sum_comp e (fun k : Fin n => (ζ ^ (e i).val * conj (ζ ^ (e j).val)) ^ k.val),
        character hn hz,Matrix.one_apply]
    simp only [e.injective.eq_iff]
    split
    · exact inv_mul_cancel₀ (by exact_mod_cast hn)
    · exact mul_zero _
  · intro i j
    rw [prod,Complex.mul_conj',norm_pow,hz.norm'_eq_one hn]
    simp [n]


def total (A : Mat I) := (trace (A * Aᴴ)).re
def diagPart (A : Mat I) := diagonal fun i => A i i
def off (A : Mat I) := ∑ i, ∑ j, if i = j then (0:ℝ) else ‖A i j‖^2
def rotate (U A : Mat I) := U*A*Uᴴ

omit [DecidableEq I] in
theorem energy (A : Mat I) : total A = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp only [total,trace,diag_apply,mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem residual (A : Mat I) : total (A - diagPart A) = off A := by
  rw [energy]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [diagPart]
  · simp [diagPart,h]

theorem split_energy (A : Mat I) : total A = total (diagPart A) + off A := by
  rw [energy,energy,off,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [diagPart]
  · simp [diagPart,h]

theorem invariant {U : Mat I} (unit : U*Uᴴ = 1) (A : Mat I) :
    total (rotate U A) = total A := by
  have u := Matrix.mul_eq_one_comm.mp unit
  have e : rotate U A * (rotate U A)ᴴ = U * (A * Aᴴ) * Uᴴ := by
    simp only [rotate,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,u,Matrix.one_mul]
  rw [total,e,trace_mul_cycle,u,Matrix.one_mul,total]

theorem flatten {U : Mat I} (h : FlatUnitary U) {A : Mat I} (tr : trace A = 0) (i : I) :
    rotate U (diagPart A) i i = 0 := by
  rw [rotate,Matrix.mul_apply]
  have q (j : I) : (U * diagPart A) i j * Uᴴ j i =
      (Fintype.card I : ℂ)⁻¹ * A j j := by
    rw [diagPart,mul_diagonal,conjTranspose_apply,Complex.star_def,← h.2 i j]
    ring
  simp only [q,← mul_sum]
  change _ * trace A = _
  rw [tr,mul_zero]

theorem two_bases {U : Mat I} (h : FlatUnitary U) {A : Mat I} (tr : trace A = 0) :
    total A ≤ off A + off (rotate U A) := by
  have e : diagPart (rotate U (A - diagPart A)) = diagPart (rotate U A) := by
    unfold diagPart
    apply congrArg (Matrix.diagonal : (I → ℂ) → Mat I)
    funext i
    change rotate U (A - diagPart A) i i = _
    rw [rotate,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,← rotate,← rotate,
      flatten h tr,sub_zero]
  have z : 0 ≤ off (rotate U (A - diagPart A)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  have k := split_energy (rotate U (A-diagPart A))
  rw [invariant h.1,residual,e] at k
  have l := split_energy (rotate U A)
  rw [invariant h.1] at l
  linarith

def center (A : Mat I) (r : ℝ) := A - (r:ℂ) • (1 : Mat I)

theorem centered_trace {A : Mat I} {r : ℝ} (t : trace A = (Fintype.card I:ℂ)*r) :
    trace (center A r) = 0 := by
  rw [center,trace_sub,trace_smul,trace_one,t,smul_eq_mul]
  ring

theorem centered_energy {A : Mat I} {r : ℝ} (t : trace A = (Fintype.card I:ℂ)*r)
    (s : Aᴴ = A) (p : A*A = A) :
    total (center A r) = Fintype.card I * (r*(1-r)) := by
  have e : (center A r)ᴴ = center A r := by
    simp [center,s,Complex.star_def]
  rw [total,e,center,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.one_mul,p,trace_sub,trace_sub,trace_smul,trace_smul,
    trace_sub,trace_smul,trace_one,t]
  simp only [smul_eq_mul]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem off_center (A : Mat I) (r : ℝ) : off (center A r) = off A := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h,center,Matrix.one_apply]

theorem rotate_center {U : Mat I} (unit : U*Uᴴ = 1) (A : Mat I) (r : ℝ) :
    rotate U (center A r) = center (rotate U A) r := by
  rw [center,rotate,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
    Matrix.smul_mul,unit]
  rfl

theorem capture {U : Mat I} (h : FlatUnitary U) {A : Mat I} {r : ℝ}
    (t : trace A = (Fintype.card I:ℂ)*r) (s : Aᴴ = A) (p : A*A = A) :
    (Fintype.card I : ℝ)*(r*(1-r)) ≤ off A + off (rotate U A) := by
  have k := two_bases h (centered_trace t)
  rwa [centered_energy t s p,rotate_center h.1,off_center,off_center] at k

end EMG.Flat
