import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.ConjTranspose

namespace EMG.Dilation
open Matrix
variable {A I J : Type*} [Ring A] [StarRing A]

/-- Only the square-root identity for the defect operator is needed. -/
theorem isometry [Fintype I] [Fintype J] [DecidableEq J]
    {V : Matrix I J A} {S : Matrix J J A} (hs : Sᴴ = S) (sq : S*S = 1 - Vᴴ*V) :
    (fromRows V S)ᴴ * fromRows V S = 1 := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,hs,sq,
    add_sub_cancel]

def colProj (W : Matrix I J A) (i : J) : Matrix I I A :=
  Matrix.of fun a b => W a i * star (W b i)

theorem self (W : Matrix I J A) (i : J) : (colProj W i)ᴴ = colProj W i := by
  ext a b
  simp [colProj]

theorem product [Fintype I] [DecidableEq J] {W : Matrix I J A} (h : Wᴴ * W = 1)
    (i j : J) (a b : I) :
    (colProj W i * colProj W j) a b = W a i * (if i = j then 1 else 0) * star (W b j) := by
  rw [← Matrix.one_apply, ← h, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  simp [colProj,mul_assoc]

theorem idempotent [Fintype I] [DecidableEq J] {W : Matrix I J A} (h : Wᴴ * W = 1)
    (i : J) : colProj W i * colProj W i = colProj W i := by
  ext a b
  rw [product h]
  simp [colProj]

theorem orthogonal [Fintype I] [DecidableEq J] {W : Matrix I J A} (h : Wᴴ * W = 1)
    {i j : J} (ne : i ≠ j) : colProj W i * colProj W j = 0 := by
  ext a b
  rw [product h]
  simp [ne]

theorem top_corner (V : Matrix I J A) (S : Matrix J J A) (i : J) (a : I)
    {x : A} (sq : V a i * star (V a i) = x) :
    colProj (fromRows V S) i (.inl a) (.inl a) = x := sq

theorem common_corner (V U : Matrix I J A) (S : Matrix J J A) (i a b : J) :
    colProj (fromRows V S) i (.inr a) (.inr b) =
    colProj (fromRows U S) i (.inr a) (.inr b) := rfl

end EMG.Dilation
