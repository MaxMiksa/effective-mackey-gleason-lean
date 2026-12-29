import EffectiveMackeyGleason.CoordinateSchedule
import Mathlib.Tactic

/-! Seven simultaneous diagonal cuts with four rows per cut. -/
namespace EMG.Codes
open Finset EffectiveMackeyGleason.CoordinateSchedule

def hexagon : List ℕ := [0,1,2,4,8,16,32,3,6,12,24,48,33]

def pairs : List ℕ :=
  [0,1,2,4,8,16,32,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,
    7,14,28,56,49,35,11,22,44,25,50,37]

def read (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def code (n i : ℕ) :=
  if n ≤ 13 then read hexagon i else if n ≤ 34 then read pairs i else i

def column (n : ℕ) (k : Fin 7) : Finset (Fin n) :=
  univ.filter fun i => (code n i.val).testBit k.val = true

def side (n : ℕ) (k : Fin 7) := smaller (column n k)

variable {n : ℕ}

theorem read_inj {l : List ℕ} (h : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (e : read l i = read l j) : i = j := by
  simp only [read, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at e
  exact h.getElem_inj_iff.mp e

theorem unique {i j : Fin n} (h : code n i = code n j) : i = j := by
  apply Fin.ext
  unfold code at h
  split at h
  · exact read_inj (l := hexagon) (by decide) (by change i.val < 13; omega)
      (by change j.val < 13; omega) h
  · split at h
    · exact read_inj (l := pairs) (by decide) (by change i.val < 34; omega)
        (by change j.val < 34; omega) h
    · exact h

theorem fits (hn : n ≤ 128) (i : Fin n) : code n i < 2 ^ 7 := by
  have aux (l : List ℕ) (hl : ∀ x ∈ l, x < 128) (hi : i.val < l.length) :
      read l i < 128 := by
    simp only [read, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hl _ (List.getElem_mem hi)
  unfold code
  split
  · exact aux hexagon (by decide) (by change i.val < 13; omega)
  · split
    · exact aux pairs (by decide) (by change i.val < 34; omega)
    · exact i.isLt.trans_le hn

theorem separates (hn : n ≤ 128) {i j : Fin n} (ne : i ≠ j) :
    ∃ k, ¬ (i ∈ side n k ↔ j ∈ side n k) := by
  by_contra! h
  apply ne
  apply unique
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have e := (smaller_iff _ i j).mp (h ⟨k,hk⟩)
    simpa [column] using e
  · have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_of_not_gt hk)
    rw [Nat.testBit_lt_two_pow ((fits hn i).trans_le b),
      Nat.testBit_lt_two_pow ((fits hn j).trans_le b)]

def locations (l : List ℕ) (m k : ℕ) :=
  (range m).filter fun i => (read l i).testBit k = true

theorem column_cap (l : List ℕ) {m : ℕ} (h : n ≤ m)
    (e : ∀ i, code n i = read l i) (k : Fin 7) :
    (side n k).card ≤ (locations l m k).card := by
  rw [side, smaller_card]
  refine (min_le_left _ _).trans (card_le_card_of_injOn Fin.val ?_ ?_)
  · intro i hi
    have t := (mem_filter.mp hi).2
    rw [e] at t
    exact mem_filter.mpr ⟨mem_range.mpr (i.isLt.trans_le h),t⟩
  · exact Fin.val_injective.injOn

theorem small_counts (k : Fin 7) :
    (locations hexagon 13 k).card ≤ 4 ∧
    (locations pairs 20 k).card ≤ 8 ∧
    (locations pairs 27 k).card ≤ 12 ∧
    (locations pairs 34 k).card ≤ 16 := by
  fin_cases k <;> decide

theorem capacity (hn : 7 ≤ n) (k : Fin 7) : (side n k).card ≤ 4 * (n / 7) := by
  obtain ⟨a,b,c,d⟩ := small_counts k
  by_cases h : n ≤ 13
  · exact (column_cap hexagon h (by simp [code,h]) k).trans (a.trans (by omega))
  by_cases g : n ≤ 34
  · have e : ∀ i, code n i = read pairs i := by simp [code,h,g]
    by_cases t : n ≤ 20
    · exact (column_cap pairs t e k).trans (b.trans (by omega))
    by_cases u : n ≤ 27
    · exact (column_cap pairs u e k).trans (c.trans (by omega))
    exact (column_cap pairs g e k).trans (d.trans (by omega))
  exact (smaller_half (column n k)).trans (by omega)

theorem four_rows (hn : 7 ≤ n) (k : Fin 7) :
    ∃ a b c d : Finset (Fin n), side n k = a ∪ (b ∪ (c ∪ d)) ∧
      Disjoint a (b ∪ (c ∪ d)) ∧ Disjoint b c ∧ Disjoint b d ∧ Disjoint c d ∧
      a.card ≤ n / 7 ∧ b.card ≤ n / 7 ∧ c.card ≤ n / 7 ∧ d.card ≤ n / 7 := by
  obtain ⟨a,ha,ea⟩ := take_card (side n k) (min (n / 7) (side n k).card) (min_le_right _ _)
  have rem : (side n k \ a).card ≤ 3 * (n / 7) := by
    rw [card_sdiff ha,ea]
    have := capacity hn k
    omega
  obtain ⟨b,c,d,e,hb,hc,hd,t⟩ := split_three _ _ rem
  refine ⟨a,b,c,d,?_,?_,hb,hc,hd,ea.le.trans (min_le_left _ _),t⟩
  · rw [← e,union_sdiff_of_subset ha]
  · rw [← e]
    exact disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i

theorem diagonal {R : Type*} [NonAssocSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (hn : n ≤ 128) (h : ∀ k, Commute A (projector R (side n k))) :
    A = Matrix.diagonal (Matrix.diag A) := by
  ext i j
  by_cases e : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ e]
    obtain ⟨k,hk⟩ := separates hn e
    exact (commute_iff_entries A _).mp (h k) i j hk

end EMG.Codes
