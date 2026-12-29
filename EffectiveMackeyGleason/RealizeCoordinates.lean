import EffectiveMackeyGleason.RealizeSpectral
import EffectiveMackeyGleason.Operator

noncomputable section
namespace EMG.Realize
open scoped Matrix.L2OpNorm

variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X}

structure Coordinates (S : Spectrum X) (n : ℕ) where
  incl : X →L[ℝ] Space n
  back : Space n →L[ℝ] X
  incl_le : ‖incl‖ ≤ 1
  back_le : ‖back‖ ≤ 1
  left : ∀ x, back (incl x) = x
  right : ∀ p : Point n, incl (back p.val) = p.val
  proj : ∀ x, S.proj x ↔ (incl x).IsHermitian ∧ incl x * incl x = incl x

namespace Coordinates
variable (R : Coordinates S n)

def forward (i : {x // S.proj x}) : Point n :=
  ⟨R.incl i.val,(R.proj _).mp i.property⟩

def inverse (p : Point n) : {x // S.proj x} :=
  ⟨R.back p.val,(R.proj _).mpr (by rw [R.right p]; exact p.property)⟩

theorem forward_inverse (p : Point n) : R.forward (R.inverse p) = p :=
  Subtype.ext (R.right p)

def compression (u : unitary (Space n)) : X →L[ℝ] X :=
  R.back.comp ((compress u).comp R.incl)

theorem compression_norm (u : unitary (Space n)) : ‖R.compression u‖ ≤ 1 := by
  have k := ((compress u).opNorm_comp_le R.incl).trans
    (mul_le_mul (compress_norm u) R.incl_le (norm_nonneg _) zero_le_one)
  refine (R.back.opNorm_comp_le _).trans ?_
  simpa only [one_mul] using mul_le_mul R.back_le k (norm_nonneg _) zero_le_one

end Coordinates

local instance : CStarAlgebra (Space n) where

def hermitianPart (n : ℕ) : Space n →L[ℝ] Operator.sa (Space n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨(1/2 : ℝ) • (x + star x),by
        change star ((1/2 : ℝ) • (x + star x)) = _
        rw [star_smul,star_trivial,star_add,star_star,add_comm]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change (1/2 : ℝ) • (x+y+star (x+y)) = _ + _
        rw [star_add,add_add_add_comm,smul_add]
      map_smul' := by
        intro c x
        apply Subtype.ext
        change (1/2 : ℝ) • (c • x + star (c • x)) = c • ((1/2 : ℝ) • (x + star x))
        rw [star_smul,star_trivial,← smul_add,smul_comm] }

theorem hermitian_fixed {x : Space n} (h : star x = x) :
    (hermitianPart n x).val = x := by
  change (1/2 : ℝ) • (x + star x) = x
  rw [h,smul_add,← add_smul,add_halves,one_smul]

def matrixCoordinates (M : Operator.Model (Space n)) : Coordinates M.spectral n where
  incl := (Operator.sa (Space n)).subtypeL
  back := hermitianPart n
  incl_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact le_rfl
  back_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(1/2 : ℝ) • (x + star x)‖ ≤ 1 * ‖x‖
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [norm_add_le x (star x),norm_star x]
  left x := Subtype.ext (hermitian_fixed x.property)
  right p := hermitian_fixed p.property.1
  proj x := M.proj x

end EMG.Realize
