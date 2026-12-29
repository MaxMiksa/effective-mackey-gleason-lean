import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

noncomputable section
namespace EMG.IntegralFlow

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- An edge is assigned to its tail when used, and to its head otherwise.
The required number of assignments is the indegree plus the supply. -/
theorem endpoint_assignment (s t : E → V) (d : V → ℕ)
    (total : ∑ v, d v = Fintype.card E)
    (bound : ∀ S : Finset V, (∑ v ∈ S, (d v : ℤ)) ≤
      ∑ e, if s e ∈ S ∨ t e ∈ S then (1 : ℤ) else 0) :
    ∃ g : E → V, (∀ e, g e = s e ∨ g e = t e) ∧
      ∀ v, (∑ e, if g e = v then (1 : ℤ) else 0) = d v := by
  classical
  let T : (Σ v, Fin (d v)) → Finset E :=
    fun a => univ.filter fun e => s e = a.1 ∨ t e = a.1
  have hall (A : Finset (Σ v, Fin (d v))) : #A ≤ #(A.biUnion T) := by
    let S := A.image Sigma.fst
    have sub : A ⊆ S.sigma (fun v => (univ : Finset (Fin (d v)))) := by
      intro a ha
      exact mem_sigma.mpr ⟨mem_image_of_mem _ ha, mem_univ _⟩
    have h := card_le_card sub
    simp only [card_sigma, card_univ, Fintype.card_fin] at h
    let C := univ.filter (fun e => s e ∈ S ∨ t e ∈ S)
    have inc : C ⊆ A.biUnion T := by
      intro e he
      rcases (mem_filter.mp he).2 with h₁ | h₂
      · obtain ⟨a, ha, eq⟩ := mem_image.mp h₁
        exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, Or.inl eq.symm⟩⟩
      · obtain ⟨a, ha, eq⟩ := mem_image.mp h₂
        exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, Or.inr eq.symm⟩⟩
    refine h.trans (le_trans ?_ (card_le_card inc))
    have B := bound S
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at B
    exact_mod_cast B
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simpa only [Fintype.card_sigma, Fintype.card_fin] using total⟩)
  refine ⟨fun e => (p.symm e).1, ?_, ?_⟩
  · intro e
    have h : p (p.symm e) ∈ T (p.symm e) := hf _
    rw [p.apply_symm_apply] at h
    exact (mem_filter.mp h).2.imp Eq.symm Eq.symm
  · intro v
    rw [← Equiv.sum_comp p, Fintype.sum_sigma]
    simp [← ite_mul]

def incoming (t : E → V) (v : V) : ℤ :=
  ∑ e, if t e = v then 1 else 0

omit [Fintype V] in
theorem incoming_sum (t : E → V) (S : Finset V) :
    ∑ v ∈ S, incoming t v = ∑ e, if t e ∈ S then (1 : ℤ) else 0 := by
  unfold incoming
  rw [sum_comm]
  simp only [sum_ite_eq]

def capacity (s t : E → V) (S : Finset V) : ℤ :=
  ∑ e, if s e ∈ S ∧ t e ∉ S then 1 else 0

omit [Fintype V] in
theorem incoming_add_capacity (s t : E → V) (S : Finset V) :
    (∑ v ∈ S, incoming t v) + capacity s t S =
      ∑ e, if s e ∈ S ∨ t e ∈ S then (1 : ℤ) else 0 := by
  rw [incoming_sum, capacity, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : t e ∈ S <;> simp [h]

/-- Unit capacities on an arbitrary finite directed multigraph.
A positive supply is net outflow. -/
theorem of_cuts (s t : E → V) (b : V → ℤ) (total : ∑ v, b v = 0)
    (cuts : ∀ S : Finset V, ∑ v ∈ S, b v ≤ capacity s t S) :
    ∃ x : E → ℕ, (∀ e, x e ≤ 1) ∧ ∀ v,
      (∑ e, if s e = v then (x e : ℤ) else 0) -
      (∑ e, if t e = v then (x e : ℤ) else 0) = b v := by
  let d := fun v => (incoming t v + b v).toNat
  have bound (S : Finset V) :
      ∑ v ∈ S, (incoming t v + b v) ≤
        ∑ e, if s e ∈ S ∨ t e ∈ S then (1 : ℤ) else 0 := by
    rw [← incoming_add_capacity, sum_add_distrib]
    exact add_le_add_left (cuts S) _
  have ht : ∑ v, (incoming t v + b v) = (Fintype.card E : ℤ) := by
    rw [sum_add_distrib, total, incoming_sum]
    simp
  have hd (v) : (d v : ℤ) = incoming t v + b v := by
    apply Int.toNat_of_nonneg
    have le : ∑ w ∈ univ.erase v, (incoming t w + b w) ≤ (Fintype.card E : ℤ) := by
      apply (bound _).trans
      calc
        _ ≤ ∑ _e : E, (1 : ℤ) := sum_le_sum fun _ _ => by split <;> decide
        _ = _ := by simp
    have eq := sum_erase_add univ (fun w => incoming t w + b w) (mem_univ v)
    rw [ht] at eq
    dsimp only at eq
    omega
  have hcard : ∑ v, d v = Fintype.card E := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    simp only [hd, ht]
  obtain ⟨g, hg, count⟩ := endpoint_assignment s t d hcard
    (fun S => by simp only [hd]; exact bound S)
  refine ⟨fun e => if g e = s e then 1 else 0, fun e => by dsimp; split <;> decide, ?_⟩
  intro v
  have eq := count v
  rw [hd, incoming] at eq
  rw [eq_sub_iff_add_eq'.mpr eq.symm, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  dsimp only
  by_cases h : g e = s e
  · simp [h]
  · rw [if_neg h]
    simp [(hg e).resolve_left h]

end EMG.IntegralFlow
