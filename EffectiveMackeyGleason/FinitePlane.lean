import EffectiveMackeyGleason.Operator
import Mathlib.Tactic

noncomputable section
namespace EMG.FinitePlane
open Operator
open scoped Matrix.L2OpNorm
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
instance algebra (n : ℕ) : CStarAlgebra (Mat n) where
  norm_mul_self_le := CStarRing.norm_mul_self_le
variable {n : ℕ}
def ray (x : Vec n) : Mat n := fun i j => x i * star (x j)
def form (x : Vec n) : sa (Mat n) :=
  ⟨ray x,by
    change star (ray x) = _
    ext i j : 2
    simp [ray, Matrix.star_apply,mul_comm]⟩
def LineFit (f : Proj (Mat n) → ℝ) (φ : sa (Mat n) →L[ℝ] ℝ) (r : ℝ) :=
  ∀ (x : Vec n), ‖x‖ = 1 → ∀ p : Proj (Mat n), p.val.val = ray x → |f p - φ p.val| ≤ r
def LocalFit (f : Proj (Mat n) → ℝ) (r : ℝ) :=
  ∀ j : NonUnitalStarAlgHom ℂ Plane (Mat n), Function.Injective j →
    ∃ φ : sa (Mat n) →L[ℝ] ℝ, ∀ p : Ray, ∀ q : Proj (Mat n), q.val.val = j p.val →
      |f q - φ q.val| ≤ r
def QuadraticFit (g : Vec n → ℝ) (r : ℝ) :=
  ∀ x y z : Vec n, ∃ φ : sa (Mat n) →L[ℝ] ℝ, ∀ v : Vec n,
    v ∈ Submodule.span ℂ ({x,y,z} : Set (Vec n)) →
      |g v - φ (form v)| ≤ r * ‖v‖^2
end EMG.FinitePlane
