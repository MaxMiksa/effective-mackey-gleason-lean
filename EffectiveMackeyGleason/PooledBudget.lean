import EffectiveMackeyGleason.PooledResidual

noncomputable section
namespace EMG.Pooled

universe u v

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The zero rectangle supplies a test even when a band is absent. -/
def emptyRectangle : Rectangle.{u,v} X where
  Test := PUnit
  inhabited := ⟨PUnit.unit⟩
  point := fun _ => 0
  read := fun _ _ _ => 0
  flip := id
  flip_point := fun _ => (neg_zero).symm
  flip_read := fun _ _ _ => rfl
  bounded := ⟨0, fun _ => by simp [oddPart]⟩

theorem empty_best : (emptyRectangle.{u,v} (X := X)).best = 0 := by
  apply le_antisymm _ (Rectangle.best_nonneg _)
  apply Rectangle.best_le _ 0
  intro t
  simp [Rectangle.residual, emptyRectangle, oddPart]

/-- Strictly larger radii suffice; no attainment of the infimum is assumed. -/
def CanFit (A : Rectangle.{u,v} X) (r : ℝ) : Prop :=
  ∀ s : ℝ, r < s → ∃ L, A.Fits L s

theorem CanFit.of_fit {A : Rectangle.{u,v} X} {r : ℝ}
    {L : X →L[ℝ] ℝ} (h : A.Fits L r) : CanFit A r :=
  fun _ hs => ⟨L, fun t => (h t).trans hs.le⟩

theorem canFit_iff {A : Rectangle.{u,v} X} {r : ℝ} : CanFit A r ↔ A.best ≤ r := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨s, hs, ht⟩ := exists_between bad
    obtain ⟨L, hL⟩ := h s hs
    exact (not_le_of_gt ht) (A.best_le L hL)
  · intro h s hs
    obtain ⟨L, hL⟩ := A.near_best (h.trans_lt hs)
    exact ⟨L, fun t => (A.residual_le_loss L t).trans hL.le⟩

abbrev Band (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Set (Rectangle.{u,v} X)

def padded (F : Band.{u,v} X) : Band.{u,v} X := insert emptyRectangle F

/-- Absolute error, with no division by the defect. -/
def cost (F : Band.{u,v} X) : ℝ := sSup (Rectangle.best '' padded F)

variable {F Q I : Band.{u,v} X} {b c d ε : ℝ}

theorem empty_mem (F : Band.{u,v} X) : emptyRectangle ∈ padded F :=
  Set.mem_insert _ _

theorem cost_le {r : ℝ} (h : ∀ A ∈ padded F, A.best ≤ r) : cost F ≤ r := by
  refine csSup_le ⟨_, emptyRectangle, empty_mem F, rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  exact h A hA

theorem cost_approach {r : ℝ} (h : r < cost F) :
    ∃ A ∈ padded F, r < A.best := by
  by_contra! bad
  exact (not_le_of_gt h) (cost_le bad)

theorem best_le_cost {r : ℝ} (h : ∀ A ∈ F, A.best ≤ r)
    {A : Rectangle.{u,v} X} (ha : A ∈ padded F) : A.best ≤ cost F := by
  refine le_csSup ⟨max 0 r, ?_⟩ ⟨A, ha, rfl⟩
  rintro _ ⟨B, hb, rfl⟩
  rcases Set.mem_insert_iff.mp hb with e | e
  · rw [e, empty_best]
    exact le_max_left _ _
  · exact (h B e).trans (le_max_right _ _)

theorem cost_empty : cost (∅ : Band.{u,v} X) = 0 := by
  simp [cost, padded, empty_best]

/-- Each legal rectangle has the single-rectangle estimate. A finite and an
infinite rectangle may be joined, and then a fourth-order rectangle may be
added. The two joined rectangles have their own fits, not a fixed optimizer. -/
structure Shared (F Q I : Band.{u,v} X) (ε : ℝ) : Prop where
  error : 0 ≤ ε
  single : ∀ A ∈ F ∪ Q ∪ I, CanFit A (147 * ε)
  simultaneous : ∀ A ∈ padded F, ∀ D ∈ padded I,
    ∃ J, Join A D J ε ∧ CanFit J (147 * ε) ∧
      ∀ B ∈ padded Q, ∃ T, Join J B T ε ∧ CanFit T (147 * ε)

namespace Shared

theorem individual (H : Shared F Q I ε) {S : Band.{u,v} X} (hS : S ⊆ F ∪ Q ∪ I) :
    0 ≤ cost S ∧ cost S ≤ 147 * ε := by
  have hs : ∀ A ∈ S, A.best ≤ 147 * ε :=
    fun A ha => canFit_iff.mp (H.single A (hS ha))
  constructor
  · have h := best_le_cost hs (empty_mem S)
    rwa [empty_best] at h
  · apply cost_le
    intro A ha
    rcases Set.mem_insert_iff.mp ha with e | e
    · rw [e, empty_best]
      exact mul_nonneg (by norm_num) H.error
    · exact hs A e

theorem pair (H : Shared F Q I ε) : cost F + cost I ≤ 148 * ε := by
  by_contra! bad
  let δ := (cost F + cost I - 148 * ε) / 2
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨A, ha, ea⟩ := cost_approach (show cost F - δ < cost F by linarith)
  obtain ⟨D, hd, ed⟩ := cost_approach (show cost I - δ < cost I by linarith)
  obtain ⟨J, hj, fit, _⟩ := H.simultaneous A ha D hd
  unfold δ at ea ed
  linarith only [ea, ed, hj.best_pair, canFit_iff.mp fit]

theorem three (H : Shared F Q I ε) : cost F + cost Q + cost I ≤ 149 * ε := by
  by_contra! bad
  let δ := (cost F + cost Q + cost I - 149 * ε) / 3
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨A, ha, ea⟩ := cost_approach (show cost F - δ < cost F by linarith)
  obtain ⟨B, hb, eb⟩ := cost_approach (show cost Q - δ < cost Q by linarith)
  obtain ⟨D, hd, ed⟩ := cost_approach (show cost I - δ < cost I by linarith)
  obtain ⟨J, hj, _, add⟩ := H.simultaneous A ha D hd
  obtain ⟨T, ht, fit⟩ := add B hb
  unfold δ at ea eb ed
  linarith only [ea, eb, ed, hj.best_three ht, canFit_iff.mp fit]

theorem bounds (H : Shared F Q I ε) :
    cost F ≤ 147 * ε ∧ cost F + cost Q + cost I ≤ 149 * ε ∧
      cost F + cost I ≤ 148 * ε :=
  ⟨(H.individual (S := F) (by intro A ha; exact Or.inl (Or.inl ha))).2, H.three, H.pair⟩

end Shared

theorem budget (H : Shared F Q I ε) (hb : b = cost F) (hc : c = cost Q) (hd : d = cost I) :
    b ≤ 147 * ε ∧ b + c + d ≤ 149 * ε ∧ b + d ≤ 148 * ε := by
  rw [hb, hc, hd]
  exact H.bounds

theorem weighted {s : ℝ} (hs : 16 ≤ s)
    (h : b ≤ 147 * ε ∧ b + c + d ≤ 149 * ε ∧ b + d ≤ 148 * ε) :
    s * b + 12 * c + 16 * d ≤ (147 * s + 28) * ε := by
  have e := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hs)
  linarith only [e, h.2.1, h.2.2]

end EMG.Pooled
