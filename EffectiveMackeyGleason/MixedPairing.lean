import EffectiveMackeyGleason.TightChargeGraph
import Mathlib.Tactic

noncomputable section
namespace EMG.TightCharge.Pairing

open Finset IntegralFlow
variable {n : ℕ}

abbrev Slot (n : ℕ) := Edge n ⊕ Edge n

def degree : Node n → ℕ := Sum.elim (fun _ => 5) (fun _ => 7)

def labels (n : ℕ) : Slot n ≃ (Σ v : Node n, Fin (degree v)) :=
  Fintype.equivOfCardEq (by
    simp [Slot, Edge, Node, Fintype.card_sigma, Fintype.sum_sum_type, degree]
    omega)

def vertex (i : Slot n) := (labels n i).1

def blocks (S : Finset (Node n)) := univ.filter fun i => vertex i ∈ S

theorem block_size (S : Finset (Node n)) :
    #(blocks S) = ∑ v ∈ S, degree v := by
  rw [blocks, card_filter]
  change (∑ i, (if (labels n i).1 ∈ S then 1 else 0 : ℕ)) = _
  rw [Equiv.sum_comp (labels n) (fun i => if i.1 ∈ S then (1 : ℕ) else 0),
    Fintype.sum_sigma]
  have aux (v : Node n) : (∑ _ : Fin (degree v), if v ∈ S then (1 : ℕ) else 0) =
      if v ∈ S then degree v else 0 := by split <;> simp_all
  simp only [aux, ← sum_filter, filter_mem_eq_inter, univ_inter]

def boundary (A : Finset (Slot n)) : ℕ :=
  ∑ e : Edge n, if (Sum.inl e ∈ A ↔ Sum.inr e ∈ A) then 0 else 1

def pull (p : Equiv.Perm (Slot n)) (S : Finset (Node n)) :=
  (blocks S).map p.symm.toEmbedding

@[simp] theorem mem_pull (p : Equiv.Perm (Slot n)) (S : Finset (Node n)) (i : Slot n) :
    i ∈ pull p S ↔ vertex (p i) ∈ S := by
  simp [pull, blocks, Equiv.symm_apply_eq]

theorem degree_count (p : Equiv.Perm (Slot n)) (v : Node n) :
    incoming (fun e => vertex (p (.inl e))) v +
    incoming (fun e => vertex (p (.inr e))) v = degree v := by
  have h := block_size ({v} : Finset (Node n))
  rw [blocks, card_filter, sum_singleton] at h
  simp only [mem_singleton] at h
  rw [← h, Nat.cast_sum, ← Equiv.sum_comp p, Fintype.sum_sum_type]
  simp [incoming]

theorem boundary_eq (p : Equiv.Perm (Slot n)) (S : Finset (Node n)) :
    (boundary (pull p S) : ℤ) =
    capacity (fun e => vertex (p (.inl e))) (fun e => vertex (p (.inr e))) S +
    capacity (fun e => vertex (p (.inr e))) (fun e => vertex (p (.inl e))) S := by
  rw [boundary, Nat.cast_sum, capacity, capacity, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases a : vertex (p (.inl e)) ∈ S <;>
    by_cases b : vertex (p (.inr e)) ∈ S <;> simp [a,b]

theorem construct (p : Equiv.Perm (Slot n))
    (h : ∀ S : Finset (Node n), #S ≤ #Sᶜ → #S ≤ boundary (pull p S)) :
    Nonempty (Mixed n) := by
  refine ⟨⟨fun e => vertex (p (.inl e)), fun e => vertex (p (.inr e)),
    fun i => degree_count p (.inl i), fun i => degree_count p (.inr i), ?_⟩⟩
  intro S
  rw [← boundary_eq]
  rcases le_total #S #Sᶜ with hs|hs
  · exact (min_le_left _ _).trans (by exact_mod_cast h S hs)
  · have hc := h Sᶜ (by simpa)
    have eq : boundary (pull p Sᶜ) = boundary (pull p S) := by
      apply sum_congr rfl
      intro e _
      simp [not_iff_not]
    rw [eq] at hc
    exact (min_le_right _ _).trans (by exact_mod_cast hc)

end EMG.TightCharge.Pairing
