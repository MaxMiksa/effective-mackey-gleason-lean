import EffectiveMackeyGleason.PooledAssembly
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

noncomputable section
namespace EMG.Pooled.Window

open Operator

universe u
variable {M : Type u} [CStarAlgebra M] {μ : Proj M → ℝ} {B ε : ℝ}

/-- The real normed space of rectangular coordinates. -/
def corner (A : Window M) : Submodule ℝ M where
  carrier := {x | raw A.e * x = x ∧ x * raw A.f = x}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  smul_mem' := by
    intro t x hx
    exact ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩

def entry (A : Window M) (p : Proj M) : A.corner :=
  ⟨A.coordinate p, by
    constructor
    · rw [coordinate, mul_smul_comm, ← mul_assoc, ← mul_assoc, A.e.property.2]
    · rw [coordinate, smul_mul_assoc, mul_assoc _ (raw A.f), A.f.property.2]⟩

def cornerLoss (A : Window M) (μ : Proj M → ℝ) (L : A.corner →L[ℝ] ℝ) : ℝ :=
  sSup (Set.range fun p : A.tests =>
    |oddPart (fun i j => μ (A.sample p.val i j)) - L (A.entry p.val)|)

def cornerBest (A : Window M) (μ : Proj M → ℝ) : ℝ :=
  sInf (Set.range (A.cornerLoss μ))

theorem loss_eq (A : Window M) (d : Datum μ B ε) (L : M →L[ℝ] ℝ) :
    (A.rectangle d).loss L = A.cornerLoss μ (L.comp A.corner.subtypeL) := rfl

/-- The infimum over ambient functionals is exactly the local infimum. -/
theorem best_eq (A : Window M) (d : Datum μ B ε) :
    (A.rectangle d).best = A.cornerBest μ := by
  unfold Rectangle.best cornerBest
  congr 1
  ext r
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨L.comp A.corner.subtypeL, (A.loss_eq d L).symm⟩
  · rintro ⟨L, rfl⟩
    obtain ⟨G, hG, _⟩ := Real.exists_extension_norm_eq A.corner L
    refine ⟨G, ?_⟩
    have e : G.comp A.corner.subtypeL = L := by
      ext x
      exact hG x
    rw [A.loss_eq d G, e]

/-- Supremum over all admissible windows, with zero for the empty band. -/
def price (μ : Proj M → ℝ) (F : Set (Window M)) : ℝ :=
  sSup (insert 0 ((fun A => A.cornerBest μ) '' F))

theorem cost_eq (d : Datum μ B ε) (F : Set (Window M)) :
    cost (band d F) = price μ F := by
  unfold cost padded band price
  congr 1
  ext r
  constructor
  · rintro ⟨R, hR, rfl⟩
    rcases Set.mem_insert_iff.mp hR with rfl | ⟨A, ha, rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl empty_best)
    · exact Set.mem_insert_of_mem _ ⟨A, ha, (A.best_eq d).symm⟩
  · intro hr
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨A, ha, rfl⟩
    · exact ⟨emptyRectangle, Set.mem_insert _ _, empty_best⟩
    · exact ⟨A.rectangle d, Set.mem_insert_of_mem _ ⟨A, ha, rfl⟩, A.best_eq d⟩

variable {F Q I S U : Set (Window M)}

/-- The single-rectangle hypothesis stated entirely on local corners. -/
def CornerEstimate (μ : Proj M → ℝ) (ε : ℝ) (U : Set (Window M)) : Prop :=
  ∀ A ∈ U, ∀ η : ℝ, ε < η → ∃ L : A.corner →L[ℝ] ℝ, ∀ p ∈ A.tests,
    |oddPart (fun i j => μ (A.sample p i j)) - L (A.entry p)| ≤ 147 * η

theorem CornerEstimate.extend (h : CornerEstimate μ ε U) : Estimate μ ε U := by
  intro A ha η hη
  obtain ⟨L, hL⟩ := h A ha η hη
  obtain ⟨G, hG, _⟩ := Real.exists_extension_norm_eq A.corner L
  refine ⟨G, fun p hp => ?_⟩
  have e : G (A.coordinate p) = L (A.entry p) := hG (A.entry p)
  rw [e]
  exact hL p hp

theorem corner_budget (d : Datum μ B ε) (hf : F ⊆ S) (hi : I ⊆ S)
    (hs : S ⊆ U) (hq : Q ⊆ U) (pair : ClosedSums F I S)
    (triple : ClosedSums S Q U) (fit : CornerEstimate μ ε U) :
    price μ F ≤ 147 * ε ∧ price μ F + price μ Q + price μ I ≤ 149 * ε ∧
      price μ F + price μ I ≤ 148 * ε := by
  simpa only [cost_eq] using (shared d hf hi hs hq pair triple fit.extend).bounds

end EMG.Pooled.Window
