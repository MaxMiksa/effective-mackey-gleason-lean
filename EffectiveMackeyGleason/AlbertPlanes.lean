import EffectiveMackeyGleason.AlbertFields
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Four fixed coordinate planes in an eight-dimensional Euclidean fibre. -/

noncomputable section
namespace EMG.Jordan.Albert
open scoped RealInnerProductSpace

variable {Y O : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O]

abbrev Axes (O : Type*) [NormedAddCommGroup O] [InnerProductSpace ℝ O] :=
  OrthonormalBasis (Fin 4 × Fin 2) ℝ O

def cut (b : Axes O) (i : Fin 4) : O →L[ℝ] O :=
  (innerSL ℝ (b (i,0))).smulRight (b (i,0)) +
  (innerSL ℝ (b (i,1))).smulRight (b (i,1))

theorem cut_apply (b : Axes O) (i : Fin 4) (x : O) :
    cut b i x = ⟪b (i,0),x⟫ • b (i,0) + ⟪b (i,1),x⟫ • b (i,1) := rfl

theorem cut_inner (b : Axes O) (i k : Fin 4) (j : Fin 2) (x : O) :
    ⟪b (i,j),cut b k x⟫ = if k = i then ⟪b (i,j),x⟫ else 0 := by
  by_cases h : k = i
  · subst k
    fin_cases j <;> simp [cut_apply,inner_add_right,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]
  · simp [cut_apply,inner_add_right,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal,h,Ne.symm h]

def coordinates (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] (b : Axes O) :
    PlaneCoordinates Y C(Y,O) where
  coord t i j := ((innerSL ℝ (b (i,j))).comp (ContinuousMap.evalCLM ℝ t)).toLinearMap
  plane i := (cut b i).compLeftContinuousCompact Y
  cut t i j k x := cut_inner b i k j (x t)
  normTest := by
    intro x r hr
    rw [ContinuousMap.norm_le _ hr]
    apply forall_congr'
    intro t
    change ‖x t‖ ≤ r ↔ ∑ i, ∑ j, ⟪b (i,j),x t⟫^2 ≤ r^2
    have eq := b.sum_sq_norm_inner (x t)
    rw [Fintype.sum_prod_type] at eq
    simp only [Real.norm_eq_abs,sq_abs] at eq
    rw [eq]
    exact (sq_le_sq₀ (norm_nonneg _) hr).symm

theorem plane_apply (b : Axes O) (i : Fin 4) (x : C(Y,O)) (t : Y) :
    (coordinates Y b).plane i x t =
      ⟪b (i,0),x t⟫ • b (i,0) + ⟪b (i,1),x t⟫ • b (i,1) := rfl

end EMG.Jordan.Albert
