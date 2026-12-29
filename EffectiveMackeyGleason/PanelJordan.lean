import EffectiveMackeyGleason.PanelBands
import EffectiveMackeyGleason.AlbertReduction

noncomputable section
namespace EMG.Panel
open SharedCosts Jordan.Albert
variable {X Y O : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O] [MulOneClass O] [StarMul O]
  [ProperSpace O] [ContinuousMul O] [ContinuousStar O]
  [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [StarModule ℝ O]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

/-- The special part uses the real estimate. The exceptional part
uses the common fixed coordinates on signed threshold meshes. -/
structure Decomposition (b : Bool) (S : Spectrum X) (g : X → ℝ) (ε : ℝ)
    (Y O : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup O] [InnerProductSpace ℝ O] [MulOneClass O] [StarMul O]
    [ProperSpace O] [ContinuousMul O] [ContinuousStar O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [StarModule ℝ O] where
  special : Sharp.Band S
  source : Bands true b special.spec (fun p => g p.val) ε
  extract : X →L[ℝ] FieldSpace Y O
  embed : FieldSpace Y O →L[ℝ] X
  toField : ∀ p, S.proj p → extract p ∈ projections
  fromField : ∀ p ∈ projections, S.proj (embed p)
  split : ∀ p, S.proj p → Sharp.part special p + embed (extract p) = p
  orth : ∀ p, S.proj p → S.orth (Sharp.part special p) (embed (extract p))
  exceptional : Chart (fun p : FieldSpace Y O => p ∈ projections)
    (g ∘ embed) b (latitudeEight b) ε

theorem jordan (b : Bool)
    (data : Data S g B ε) (h : Decomposition b S g ε Y O) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ ((amount true b+albertThree b+1)*ε) := by
  obtain ⟨L,k⟩ := global_fit (Sharp.restrict h.special data) h.source
  obtain ⟨M,m⟩ := three_fit h.exceptional
  refine ⟨L.comp h.special.retr+M.comp h.extract,fun p hp => ?_⟩
  have a := data.add _ _ (h.special.proj _ (h.special.image p hp))
    (h.fromField _ (h.toField p hp)) (h.orth p hp)
  change |g (Sharp.part h.special p + h.embed (h.extract p)) -
    g (Sharp.part h.special p) - g (h.embed (h.extract p))| ≤ ε at a
  rw [h.split p hp] at a
  have u := abs_le.mp (k _ (h.special.image p hp))
  have v := abs_le.mp (m _ (h.toField p hp))
  unfold Sharp.part at a
  simp only [Function.comp_apply] at v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,albertThree]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,u.1,v.1],
    by linarith only [(abs_le.mp a).2,u.2,v.2]⟩

theorem jordan_unrestricted
    (data : Data S g B ε) (h : Decomposition false S g ε Y O) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (25460*ε) := by
  have t := jordan false data h
  norm_num [amounts.2.2.1,SharedCosts.unrestricted.2.2.2.2] at t
  exact t

theorem jordan_local_borel
    (data : Data S g B ε) (h : Decomposition true S g ε Y O) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (19972*ε) := by
  have t := jordan true data h
  norm_num [amounts.2.2.2,SharedCosts.borel.2.2.2.2] at t
  exact t

end EMG.Panel
