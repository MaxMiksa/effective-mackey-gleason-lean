import EffectiveMackeyGleason.RayFieldAverage
import EffectiveMackeyGleason.RayFieldData
import EffectiveMackeyGleason.RayFieldMotion
import EffectiveMackeyGleason.NineRays
import EffectiveMackeyGleason.BlockInputs

noncomputable section
namespace EMG.RayField

open ComplexCharts Operator NineRays
open scoped Matrix.L2OpNorm

def matrix (p : Ray) : Hermitian := ⟨p.val,p.property.1⟩

theorem scalar_fit {g : Ray → ℝ} {R : ℝ}
    (hg : BorelFit.Test g) (hr : 0 ≤ R)
    (pair : ∀ p q u v z, Triple p q z → Triple u v z →
      |g p + g q - (g u + g v)| ≤ R) :
    ∃ L : Hermitian →ₗ[ℝ] ℝ, ∀ p, |g p - L (matrix p)| ≤ (65/16)*R := by
  letI := EMG.MatrixSpace.metric matrixModel
  letI : TopologicalSpace (EMG.MatrixSpace.Ray model) :=
    (EMG.MatrixSpace.metric matrixModel).toUniformSpace.toTopologicalSpace
  letI := EMG.MatrixSpace.compact matrixModel
  let A := Invariant.modelSpace (BlockInputs.geometry matrixModel).some
  let point : EMG.MatrixSpace.Ray model → Ray := fun x => ⟨x.val.val,x.val.property,x.property⟩
  have ct : Continuous point := by
    apply continuous_induced_rng.mpr
    exact (EMG.MatrixSpace.inducing matrixModel).continuous
  have frame (x y z : EMG.MatrixSpace.Ray model) (h : model.frame x.val y.val z.val) :
      Triple (point x) (point y) (point z) := congrArg Subtype.val h.2.2.2
  obtain ⟨L,hL⟩ := common_fit A _ (hg.comp ct) hr (fun x y u v z i k =>
    pair _ _ _ _ _ (frame x y z i) (frame u v z k))
  exact ⟨L,fun p => hL ⟨matrix p,p.property.2⟩⟩

variable {M : Type*} [CStarAlgebra M] {f : Proj M → ℝ} {B ε : ℝ}

/-- The embedding may have a proper support projection. -/
def inclusion (j : NonUnitalStarAlgHom ℂ Plane M) : Hermitian →ₗ[ℝ] sa M where
  toFun x := ⟨j x.val,x.property.map j⟩
  map_add' x y := Subtype.ext (map_add j x.val y.val)
  map_smul' r x := by
    apply Subtype.ext
    change j (r • x.val) = r • j x.val
    rw [← Complex.coe_smul,← Complex.coe_smul,map_smul]

theorem continuous_extension {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i : V →ₗ[ℝ] W) (hi : Function.Injective i) (L : V →ₗ[ℝ] ℝ) :
    ∃ φ : W →L[ℝ] ℝ, ∀ x, φ (i x) = L x := by
  let F := LinearEquiv.ofInjective i hi
  let l := (L.comp F.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨φ,h,_⟩ := Real.exists_extension_norm_eq (LinearMap.range i) l
  refine ⟨φ,fun x => ?_⟩
  change φ (F x).val = L x
  rw [h]
  change L (F.symm (F x)) = L x
  rw [F.symm_apply_apply]

theorem local_fit (j : NonUnitalStarAlgHom ℂ Plane M) (hj : Function.Injective j)
    (d : Datum f B ε) (hm : LocalBorel (readout f)) :
    ∃ φ : sa M →L[ℝ] ℝ, ∀ p : Ray, |pull j f p - φ (image j p)| ≤ (65/8)*ε := by
  have test : BorelFit.Test (pull j f) := ⟨pull_borel j hj hm,B,fun _ => d.bound _⟩
  obtain ⟨L,h⟩ := scalar_fit test (show 0 ≤ 2*ε from mul_nonneg (by norm_num) d.error)
    (by
      intro p q u v z k m
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp (pull_join j d p q z k),
        abs_le.mp (pull_join j d u v z m)])
  letI : FiniteDimensional ℝ Hermitian :=
    FiniteDimensional.of_injective matrixModel.val matrixModel.faithful
  have inj : Function.Injective (inclusion j) := fun _ _ e =>
    Subtype.ext (hj (congrArg (fun x : sa M => x.val) e))
  obtain ⟨φ,hφ⟩ := continuous_extension (V := Hermitian) (W := sa M) (inclusion j) inj L
  refine ⟨φ,fun p => ?_⟩
  change |pull j f p - φ (inclusion j (matrix p))| ≤ _
  rw [hφ]
  linarith [h p]

end EMG.RayField
