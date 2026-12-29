import EffectiveMackeyGleason.RealRetraction
import EffectiveMackeyGleason.MatrixTransport

noncomputable section
namespace EMG.RealRetraction
open MatrixTransport Matrix
open scoped Matrix.L2OpNorm
attribute [local instance] MatrixTransport.realSpace
abbrev R (n : ℕ) := ↥(selfAdjoint (Mat ℝ n))
variable {n : ℕ}

instance space (n : ℕ) : NormedSpace ℝ (R n) where
  norm_smul_le r x := norm_smul_le r x.val

def extend : R n →ₗ[ℝ] A n where
  toFun x := ⟨x.val.map Complex.ofReal,by
    change star (x.val.map Complex.ofReal) = _
    have h : star x.val = x.val := x.property
    ext i j : 2
    have e := congrArg (fun a : Mat ℝ n => a i j) h
    simp only [Matrix.star_apply,star_trivial] at e
    simp [Matrix.star_apply,e]⟩
  map_add' x y := by
    apply Subtype.ext
    change (x.val + y.val).map Complex.ofReal = x.val.map Complex.ofReal + y.val.map Complex.ofReal
    ext i j : 2; simp
  map_smul' r x := by
    apply Subtype.ext
    change (r • x.val).map Complex.ofReal = r • x.val.map Complex.ofReal
    ext i j : 2; simp [Complex.real_smul]

def project : A n →ₗ[ℝ] R n where
  toFun x := ⟨x.val.map Complex.re,by
    change star (x.val.map Complex.re) = _
    have h : star x.val = x.val := x.property
    ext i j : 2
    have e := congrArg (fun a : Mat ℂ n => (a i j).re) h
    simp [Matrix.star_apply] at e ⊢
    exact e⟩
  map_add' x y := by
    apply Subtype.ext
    change (x.val + y.val).map Complex.re = x.val.map Complex.re + y.val.map Complex.re
    ext i j : 2; simp
  map_smul' r x := by
    apply Subtype.ext
    change (r • x.val).map Complex.re = r • x.val.map Complex.re
    ext i j : 2; simp [Complex.real_smul]

def embed (n : ℕ) : R n →L[ℝ] A n :=
  extend.mkContinuous 1 (fun x => by rw [one_mul]; exact inclusion x.val)

def retr (n : ℕ) : A n →L[ℝ] R n :=
  project.mkContinuous 1 (fun x => by rw [one_mul]; exact contraction x.val)

theorem real_retract {K : ℝ} (h : Kzero (A n) K) : Kzero (R n) K := by
  apply SharpCapacity.retract h (embed n) (retr n)
    (fun x => inclusion x.val) (fun x => contraction x.val)
  intro y
  apply Subtype.ext
  ext i j : 2
  rfl

end EMG.RealRetraction
