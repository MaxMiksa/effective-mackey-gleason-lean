import EffectiveMackeyGleason.NineRays
import EffectiveMackeyGleason.BlockInputs
import EffectiveMackeyGleason.RayModulus

noncomputable section
namespace EMG.ScalarFit
open ComplexCharts NineRays Constants Operator
open scoped Matrix.L2OpNorm

variable {f : Ray → ℝ} {B R : ℝ}

def point (x : Hermitian) (h : isRay x) : Ray := ⟨x.val,x.property,h⟩

open Classical in
def extend (f : Ray → ℝ) (x : Hermitian) := if h : isRay x then f (point x h) else 0

theorem on_ray (x : Hermitian) (h : isRay x) : extend f x = f (point x h) := by
  simp only [extend,dif_pos h]

theorem bounded (hb : ∀ p, |f p| ≤ B) :
    ∀ x, model.ray x → |extend f x| ≤ B := by
  intro x hx
  rw [on_ray _ hx]
  exact hb _

theorem frame (hf : RayModulus.FrameBound f R) :
    Radial.FrameBound model (extend f) R := by
  rintro x y z ⟨hx,hy,hz,e⟩
  rw [on_ray _ hx,on_ray _ hy,on_ray _ hz]
  exact hf _ _ _ (congrArg Subtype.val e)

def form (q : Hermitian →ₗ[ℝ] ℝ) (p : Ray) := q ⟨p.val,p.property.1⟩

theorem unrestricted (hb : ∀ p, |f p| ≤ B) (hf : RayModulus.FrameBound f R) :
    ∃ q : Hermitian →ₗ[ℝ] ℝ, ∀ p, |f p - form q p| ≤ G₁ * R := by
  obtain ⟨q,k⟩ := BlockInputs.scalar matrixModel (extend f) B R
    (RayModulus.nonnegative hf) (bounded hb) (frame hf)
  refine ⟨q,fun p => ?_⟩
  let x : Hermitian := ⟨p.val,p.property.1⟩
  have h := k x p.property.2
  rw [on_ray x p.property.2] at h
  exact h

theorem measurable (h : @Measurable Ray ℝ (borel Ray) _ f) :
    BlockInputs.BorelOn matrixModel (extend f) := by
  letI := MatrixSpace.metric matrixModel
  letI : TopologicalSpace (MatrixSpace.Ray model) := (MatrixSpace.metric matrixModel).toUniformSpace.toTopologicalSpace
  letI := borel (MatrixSpace.Ray model)
  letI : BorelSpace (MatrixSpace.Ray model) := ⟨rfl⟩
  letI := borel Ray
  letI : BorelSpace Ray := ⟨rfl⟩
  let a : MatrixSpace.Ray model → Ray := fun x => point x.val x.property
  have ct : Continuous a := by
    apply continuous_induced_rng.mpr
    exact (MatrixSpace.inducing matrixModel).continuous
  have eq : (fun x : MatrixSpace.Ray model => extend f x.val) = f ∘ a :=
    funext fun x => on_ray _ x.property
  change Measurable (fun x : MatrixSpace.Ray model => extend f x.val)
  rw [eq]
  exact h.comp ct.measurable

theorem local_borel (hb : ∀ p, |f p| ≤ B) (hf : RayModulus.FrameBound f R)
    (h : @Measurable Ray ℝ (borel Ray) _ f) :
    ∃ q : Hermitian →ₗ[ℝ] ℝ, ∀ p, |f p - form q p| ≤ G₀ * R := by
  obtain ⟨q,k⟩ := BlockInputs.measurable_fit matrixModel (measurable h)
    (RayModulus.nonnegative hf) (bounded hb) (frame hf)
  refine ⟨q,fun p => ?_⟩
  let x : Hermitian := ⟨p.val,p.property.1⟩
  have t := k x p.property.2
  rw [on_ray x p.property.2] at t
  exact t

end EMG.ScalarFit
