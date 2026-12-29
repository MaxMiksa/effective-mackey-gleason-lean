import EffectiveMackeyGleason.AlbertComplex
import EffectiveMackeyGleason.AlbertReal

/-! Assembly of the exceptional cover. The analytic inputs are boundedness
and fits on diagonal projections, balanced complex corners and real charts.
No choice of a common model or of a spectral extension is an input. -/

noncomputable section
namespace EMG.Jordan.Albert

variable {Y O : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O] [MulOneClass O] [StarMul O]
  [ProperSpace O] [ContinuousMul O] [ContinuousStar O]
  [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [StarModule ℝ O]

structure LocalFits (μ : FieldSpace Y O → ℝ) (b c r : ℝ) : Prop where
  boolean : ∃ L, Fits μ bits b L
  complex : ∀ i (g : Chart Y O), ∃ L, Fits μ (tests i g.space) c L
  real : ∀ g : Frame Y O, ∃ L, Fits μ g.model r L

variable (A : Composition O) (h : Extreme Y) (basis : Axes O)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {μ : FieldSpace Y O → ℝ} {b c r B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ p ∈ projections, |μ p| ≤ B) (localFits : LocalFits μ b c r)

def cover : Σ F, AlbertCover μ F projections C(Y,O) b c r := by
  let F := Classical.choose (comparisonFunction A h hb bound)
  have vals := Classical.choose_spec (comparisonFunction A h hb bound)
  refine ⟨F,{
    diag := diagonal
    entry := entry
    slot := slot
    decompose := fun p _ => decompose p
    half := fun _ hp => half hp
    planes := fun i => planeCover A h basis i (localFits.complex i) (vals.2 i)
    boolean := ?_
    realModels := Set.range Frame.model
    realFit := ?_
    common := ?_ }⟩
  · obtain ⟨L,hL⟩ := localFits.boolean
    exact ⟨bits,L,hL,vals.1⟩
  · rintro _ ⟨g,rfl⟩
    exact localFits.real g
  · intro p hp
    obtain ⟨g,hg⟩ := realChart A h nm ns hp
    exact ⟨g.model,⟨g,rfl⟩,hg,Layers.enlarge (vals.1 p hp) (g.bits A),
      fun i => Layers.enlarge (vals.2 i (entry i p)) (g.ray A hg i)⟩

include A h basis nm ns hb bound localFits in
theorem exceptionalFit (bp : 0 ≤ b) (cp : 0 ≤ c) (rp : 0 ≤ r) :
    ∃ L, Fits μ projections (5*r + b + 39*c) L :=
  (cover A h basis nm ns hb bound localFits).2.fit bp cp rp

end EMG.Jordan.Albert
