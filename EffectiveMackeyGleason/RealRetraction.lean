import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

noncomputable section
namespace EMG.RealRetraction
open Matrix Finset
open scoped Matrix.L2OpNorm

variable {n : ℕ}
abbrev Mat (𝕜 : Type) (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜
abbrev Vec (𝕜 : Type) (n : ℕ) := EuclideanSpace 𝕜 (Fin n)

def re (x : Vec ℂ n) : Vec ℝ n := (EuclideanSpace.equiv _ ℝ).symm fun i => (x i).re
def im (x : Vec ℂ n) : Vec ℝ n := (EuclideanSpace.equiv _ ℝ).symm fun i => (x i).im
def inc (x : Vec ℝ n) : Vec ℂ n := (EuclideanSpace.equiv _ ℂ).symm fun i => (x i : ℂ)

def act {𝕜 : Type} [RCLike 𝕜] (a : Mat 𝕜 n) (x : Vec 𝕜 n) : Vec 𝕜 n :=
  (EuclideanSpace.equiv _ 𝕜).symm (a *ᵥ x)

theorem squares (x : Vec ℂ n) : ‖x‖ ^ 2 = ‖re x‖ ^ 2 + ‖im x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change ‖x i‖ ^ 2 = ‖(x i).re‖ ^ 2 + ‖(x i).im‖ ^ 2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,sq,sq]

theorem inc_norm (x : Vec ℝ n) : ‖inc x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro i _
  change ‖(x i : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real]

theorem norm_re (x : Vec ℂ n) : ‖re x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [squares]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem act_re (a : Mat ℝ n) (x : Vec ℂ n) :
    re (act (a.map Complex.ofReal) x) = act a (re x) := by
  apply PiLp.ext
  intro i
  change ((a.map Complex.ofReal *ᵥ ⇑x) i).re = (a *ᵥ ⇑(re x)) i
  simp [mulVec,dotProduct,Complex.re_sum,re]

theorem act_im (a : Mat ℝ n) (x : Vec ℂ n) :
    im (act (a.map Complex.ofReal) x) = act a (im x) := by
  apply PiLp.ext
  intro i
  change ((a.map Complex.ofReal *ᵥ ⇑x) i).im = (a *ᵥ ⇑(im x)) i
  simp [mulVec,dotProduct,Complex.im_sum,im]

theorem act_inc (a : Mat ℂ n) (x : Vec ℝ n) :
    re (act a (inc x)) = act (a.map Complex.re) x := by
  apply PiLp.ext
  intro i
  change ((a *ᵥ ⇑(inc x)) i).re = _
  simp [mulVec,dotProduct,Complex.re_sum,inc,act]

theorem contraction (a : Mat ℂ n) : ‖a.map Complex.re‖ ≤ ‖a‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖act (a.map Complex.re) x‖ ≤ _
  rw [← act_inc]
  exact (norm_re _).trans (by simpa only [inc_norm] using Matrix.l2_opNorm_mulVec a (inc x))

theorem inclusion (a : Mat ℝ n) : ‖a.map Complex.ofReal‖ ≤ ‖a‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖act (a.map Complex.ofReal) x‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [squares,act_re,act_im,mul_pow,squares,mul_add]
  have b (y : Vec ℝ n) : ‖act a y‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (Matrix.l2_opNorm_mulVec a y)
  exact add_le_add (b _) (b _)

end EMG.RealRetraction
