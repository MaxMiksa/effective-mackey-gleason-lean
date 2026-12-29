import EffectiveMackeyGleason.RegularGraph

/-! Reindexing a balanced bipartite graph as a matrix of edge multiplicities. -/

noncomputable section
namespace EMG.RegularGraph

open Finset

variable {V E : Type} {n : ℕ}

/-- An enumeration of the two classes, together with the two indices of each
edge. Reversing an edge does not affect its two indices. -/
structure BipartiteIndex (s t : E → V) (n : ℕ) where
  vertices : (Fin n ⊕ Fin n) ≃ V
  left : E → Fin n
  right : E → Fin n
  ends : ∀ e,
    (s e = vertices (.inl (left e)) ∧ t e = vertices (.inr (right e))) ∨
    (t e = vertices (.inl (left e)) ∧ s e = vertices (.inr (right e)))

theorem bipartiteIndex_exists [Fintype V] (s t : E → V) (a : V → ℝ)
    (unit : ∀ v, |a v| = 1) (opposite : ∀ e, a (s e) = -a (t e))
    (hl : (univ.filter fun v => a v = 1).card = n)
    (hr : (univ.filter fun v => a v = -1).card = n) :
    Nonempty (BipartiteIndex s t n) := by
  let P := fun v => a v = 1
  have neg (v) : ¬ P v ↔ a v = -1 := by
    unfold P
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (unit v) with h | h <;>
      norm_num [h]
  let l : {v // P v} ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype]
    exact hl)
  let r : {v // ¬ P v} ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype]
    simpa only [neg] using hr)
  let b := (Equiv.sumCongr l.symm r.symm).trans (Equiv.sumCompl P)
  have pair (x y : V) (hx : P x) (hy : ¬ P y) :
      ∃ i j, x = b (.inl i) ∧ y = b (.inr j) := by
    refine ⟨l ⟨x,hx⟩,r ⟨y,hy⟩,?_⟩
    simp [b]
  have orient (e) : ∃ i j,
      (s e = b (.inl i) ∧ t e = b (.inr j)) ∨
      (t e = b (.inl i) ∧ s e = b (.inr j)) := by
    by_cases h : P (s e)
    · obtain ⟨i,j,k⟩ := pair (s e) (t e) h ((neg _).mpr (by
        unfold P at h
        linarith only [opposite e,h]))
      exact ⟨i,j,.inl k⟩
    · obtain ⟨i,j,k⟩ := pair (t e) (s e) (by
        unfold P
        linarith only [opposite e,(neg _).mp h]) h
      exact ⟨i,j,.inr k⟩
  choose L R h using orient
  exact ⟨⟨b,L,R,h⟩⟩

namespace BipartiteIndex

variable {s t : E → V} (b : BipartiteIndex s t n) [Fintype E]

def weight (i j : Fin n) : ℕ :=
  ∑ e, if b.left e = i then (if b.right e = j then 1 else 0) else 0

theorem row (i : Fin n) :
    ∑ j, b.weight i j = ∑ e, if b.left e = i then 1 else 0 := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : b.left e = i <;> simp [h]

theorem column (j : Fin n) :
    ∑ i, b.weight i j = ∑ e, if b.right e = j then 1 else 0 := by
  unfold weight
  rw [sum_comm]
  simp

theorem degrees [DecidableEq V] {d : ℕ}
    (reg : ∀ v, (∑ e, ((if s e = v then 1 else 0) + (if t e = v then 1 else 0))) = d) :
    (∀ i, ∑ j, b.weight i j = d) ∧ (∀ j, ∑ i, b.weight i j = d) := by
  constructor
  · intro i
    rw [b.row, ← reg (b.vertices (.inl i))]
    apply sum_congr rfl
    intro e _
    rcases b.ends e with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [h,k]
  · intro j
    rw [b.column, ← reg (b.vertices (.inr j))]
    apply sum_congr rfl
    intro e _
    rcases b.ends e with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [h,k]

theorem simple
    (unique : ∀ e f, (s e = s f ∧ t e = t f) ∨ (s e = t f ∧ t e = s f) → e = f)
    (i j : Fin n) : b.weight i j ≤ 1 := by
  classical
  have count : b.weight i j = (univ.filter fun e => b.left e = i ∧ b.right e = j).card := by
    rw [card_eq_sum_ones,sum_filter]
    unfold weight
    apply sum_congr rfl
    intro e _
    by_cases h : b.left e = i <;> simp [h]
  rw [count,card_le_one]
  intro e he f hf
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  obtain ⟨kl,kr⟩ := (mem_filter.mp hf).2
  apply unique
  rcases b.ends e with ⟨a,c⟩ | ⟨a,c⟩ <;>
    rcases b.ends f with ⟨d,g⟩ | ⟨d,g⟩ <;> simp [a,c,d,g,hl,hr,kl,kr]

theorem sum_weight (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, (b.weight i j : ℝ) * f i j) = ∑ e, f (b.left e) (b.right e) := by
  simp only [weight, Nat.cast_sum, sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [ite_mul]

theorem adjacency (u v : Fin n → ℝ) (z : V → ℝ)
    (hz : ∀ x, z (b.vertices x) = Sum.elim u v x) :
    (∑ i, ∑ j, (b.weight i j : ℝ) * u i * v j) = ∑ e, z (s e) * z (t e) := by
  simp only [mul_assoc]
  rw [b.sum_weight (fun i j => u i * v j)]
  apply sum_congr rfl
  intro e _
  rcases b.ends e with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [h,k,hz,mul_comm]

theorem upper [Fintype V]
    (spec : ∀ z : V → ℝ, (∑ v, z v) = 0 →
      2 * (∑ e, z (s e) * z (t e)) ≤ 2 * Real.sqrt 6 * ∑ v, ‖z v‖ ^ 2)
    (u v : Fin n → ℝ) (h : (∑ i, u i) + ∑ j, v j = 0) :
    2 * (∑ i, ∑ j, (b.weight i j : ℝ) * u i * v j) ≤
      2 * Real.sqrt 6 * ((∑ i, u i ^ 2) + ∑ j, v j ^ 2) := by
  let z := fun x => Sum.elim u v (b.vertices.symm x)
  have hz (x) : z (b.vertices x) = Sum.elim u v x := by simp [z]
  have zero : ∑ x, z x = 0 := by
    rw [← b.vertices.sum_comp z,Fintype.sum_sum_type]
    simpa only [hz,Sum.elim_inl,Sum.elim_inr] using h
  rw [b.adjacency u v z hz]
  have k := spec z zero
  rw [← b.vertices.sum_comp (fun x => ‖z x‖ ^ 2),Fintype.sum_sum_type] at k
  simpa only [hz,Sum.elim_inl,Sum.elim_inr,Real.norm_eq_abs,sq_abs] using k

end BipartiteIndex
end EMG.RegularGraph
