import EffectiveMackeyGleason.FinalBands
import EffectiveMackeyGleason.AlbertReduction

noncomputable section
namespace EMG.Final
open Mode Jordan.Albert
variable {X Y O : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O] [MulOneClass O] [StarMul O]
  [ProperSpace O] [ContinuousMul O] [ContinuousStar O]
  [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [StarModule ℝ O]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

/-- The special part uses the real estimate. The exceptional part
requires scalar tests, not a prescribed family of covering subspaces. -/
structure Decomposition (b : Mode) (S : Spectrum X) (g : X → ℝ) (ε : ℝ)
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
  algebra : Jordan.Composition O
  extreme : Extreme Y
  basis : Axes O
  norm_mul : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖
  norm_star : ∀ x : O, ‖star x‖ = ‖x‖
  tests : ScalarFits (g ∘ embed) (29*ε) (complexTwo b*ε) (three true b*ε)

theorem jordan (b : Mode)
    (data : Data S g B ε) (h : Decomposition b S g ε Y O) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ ((total true b+exceptional b+1)*ε) := by
  obtain ⟨L,k⟩ := global_fit (Sharp.restrict h.special data) h.source
  have e := data.error_nonneg
  have hc : 0 ≤ complexTwo b := by cases b <;> norm_num [complexTwo]
  have hr : 0 ≤ three true b := by cases b <;> norm_num [three,rankOne]
  obtain ⟨M,m⟩ := scalarFit h.algebra h.norm_mul h.norm_star h.extreme h.basis
    data.bound_nonneg (fun p hp => data.bound _ (h.fromField p hp)) h.tests
    (by positivity) (by positivity) (by positivity)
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
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,exceptional]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,u.1,v.1],
    by linarith only [(abs_le.mp a).2,u.2,v.2]⟩

theorem jordan_unrestricted
    (data : Data S g B ε) (h : Decomposition unrestricted S g ε Y O) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (245440*ε) := by
  simpa only [jordan_costs.2.2.1] using jordan unrestricted data h

theorem jordan_local_borel
    (data : Data S g B ε) (h : Decomposition localBorel S g ε Y O) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (85647*ε) := by
  simpa only [jordan_costs.2.2.2] using jordan localBorel data h

end EMG.Final
