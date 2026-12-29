import EffectiveMackeyGleason.PooledProjection

noncomputable section
namespace EMG.Pooled

open Operator

universe u v

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {F Q I S U : Band.{u,v} X} {ε : ℝ}

theorem join_empty_left (A : Rectangle.{u,v} X) (h : 0 ≤ ε) :
    Join emptyRectangle A A ε := by
  intro _ t
  refine ⟨t, ?_, ?_⟩
  · simp [emptyRectangle]
  · intro i j
    simpa [emptyRectangle] using h

theorem join_empty_right (A : Rectangle.{u,v} X) (h : 0 ≤ ε) :
    Join A emptyRectangle A ε := by
  intro t _
  refine ⟨t, ?_, ?_⟩
  · simp [emptyRectangle]
  · intro i j
    simpa [emptyRectangle] using h

/-- Closure under joining two families, allowing the output family to be larger. -/
def SumsInto (F I S : Band.{u,v} X) (ε : ℝ) : Prop :=
  ∀ A ∈ F, ∀ D ∈ I, ∃ J ∈ S, Join A D J ε

theorem SumsInto.padded_sum (h : SumsInto F I S ε) (he : 0 ≤ ε)
    (hf : F ⊆ S) (hi : I ⊆ S) : SumsInto (padded F) (padded I) (padded S) ε := by
  intro A ha D hd
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · exact ⟨D, Set.insert_subset_insert hi hd, join_empty_left D he⟩
  rcases Set.mem_insert_iff.mp hd with rfl | hd
  · exact ⟨A, Set.mem_insert_of_mem _ (hf ha), join_empty_right A he⟩
  obtain ⟨J, hJ, e⟩ := h A ha D hd
  exact ⟨J, Set.mem_insert_of_mem _ hJ, e⟩

/-- A single fit theorem on the ambient family gives the shared hypotheses.
The intermediate family contains the first and third bands and their sums. -/
theorem Shared.of_sums (he : 0 ≤ ε) (hf : F ⊆ S) (hi : I ⊆ S)
    (hs : S ⊆ U) (hq : Q ⊆ U) (pair : SumsInto F I S ε)
    (triple : SumsInto S Q U ε) (fit : ∀ A ∈ U, CanFit A (147 * ε)) :
    Shared F Q I ε := by
  have hp : ∀ A ∈ padded U, CanFit A (147 * ε) := by
    intro A ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · rw [canFit_iff, empty_best]
      exact mul_nonneg (by norm_num) he
    · exact fit A ha
  refine ⟨he, ?_, ?_⟩
  · intro A ha
    apply fit A
    rcases ha with (a | a) | a
    · exact hs (hf a)
    · exact hq a
    · exact hs (hi a)
  · intro A ha D hd
    obtain ⟨J, hj, e⟩ := pair.padded_sum he hf hi A ha D hd
    refine ⟨J, e, hp J (Set.insert_subset_insert hs hj), ?_⟩
    intro B hb
    obtain ⟨T, ht, k⟩ := triple.padded_sum he hs hq J hj B hb
    exact ⟨T, k, hp T ht⟩

namespace Window

variable {M : Type u} [CStarAlgebra M] {μ : Proj M → ℝ} {B : ℝ}
variable {F Q I S U : Set (Window M)}

def band (d : Datum μ B ε) (F : Set (Window M)) : Band.{u,u} M :=
  (fun A : Window M => A.rectangle d) '' F

def ClosedSums (F I S : Set (Window M)) : Prop :=
  ∀ A ∈ F, ∀ D ∈ I, ∃ J ∈ S, Sum A D J

theorem band_mono (d : Datum μ B ε) (h : F ⊆ S) : band d F ⊆ band d S :=
  Set.image_mono h

theorem ClosedSums.sumsInto (h : ClosedSums F I S) (d : Datum μ B ε) :
    SumsInto (band d F) (band d I) (band d S) ε := by
  rintro _ ⟨A, ha, rfl⟩ _ ⟨D, hd, rfl⟩
  obtain ⟨J, hj, e⟩ := h A ha D hd
  exact ⟨J.rectangle d, ⟨J, hj, rfl⟩, e.join d⟩

/-- A positive upper bound for the defect may approach the actual defect,
including when the actual defect vanishes. -/
def Estimate (μ : Proj M → ℝ) (ε : ℝ) (U : Set (Window M)) : Prop :=
  ∀ A ∈ U, ∀ η : ℝ, ε < η → ∃ L : M →L[ℝ] ℝ, ∀ p ∈ A.tests,
    |oddPart (fun i j => μ (A.sample p i j)) - L (A.coordinate p)| ≤ 147 * η

theorem Estimate.canFit (fit : Estimate μ ε U) (d : Datum μ B ε) :
    ∀ A ∈ band d U, CanFit A (147 * ε) := by
  rintro _ ⟨A, ha, rfl⟩ r hr
  obtain ⟨L, hL⟩ := fit A ha (r / 147) (by linarith)
  refine ⟨L, fun p => ?_⟩
  exact (hL p.val p.property).trans (by linarith)

theorem shared (d : Datum μ B ε) (hf : F ⊆ S) (hi : I ⊆ S)
    (hs : S ⊆ U) (hq : Q ⊆ U) (pair : ClosedSums F I S)
    (triple : ClosedSums S Q U) (fit : Estimate μ ε U) :
    Shared (band d F) (band d Q) (band d I) ε :=
  Shared.of_sums d.error (band_mono d hf) (band_mono d hi) (band_mono d hs)
    (band_mono d hq) (pair.sumsInto d) (triple.sumsInto d) (fit.canFit d)

end Window

end EMG.Pooled
