import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Finset.SDiff

/-!
Coordinate cuts for the finite schedules. Rounds and coordinates are
numbered from zero. Complementing a cut preserves its separation relation.
-/

namespace EffectiveMackeyGleason.CoordinateSchedule

open Finset

def rounds (n : ℕ) := if n ≤ 4 then 2 else 15

def bits (n k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => i.val.testBit k = true

/-- The middle orders use coordinate pulses; the other orders read bits. -/
def raw (n : ℕ) (k : Fin (rounds n)) : Finset (Fin n) :=
  if 5 ≤ n ∧ n ≤ 14 then univ.filter fun i => i.val = k.val else bits n k.val

def smaller {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n) :=
  if s.card ≤ sᶜ.card then s else sᶜ

def cut (n : ℕ) (k : Fin (rounds n)) := smaller (raw n k)

variable {n : ℕ}

theorem rounds_low (hn : n ≤ 4) : rounds n = 2 := by simp [rounds,hn]

theorem rounds_main (hn : 5 ≤ n) : rounds n = 15 := if_neg (by omega)

theorem low_bits (hn : n ≤ 4) (k : Fin (rounds n)) :
    raw n k = bits n k.val := if_neg (by omega)

theorem high_bits (hn : 15 ≤ n) (k : Fin (rounds n)) :
    raw n k = bits n k.val := if_neg (by omega)

theorem smaller_card (s : Finset (Fin n)) :
    (smaller s).card = min s.card sᶜ.card := by
  unfold smaller
  split
  · exact (min_eq_left (by assumption)).symm
  · exact (min_eq_right (le_of_not_ge (by assumption))).symm

theorem smaller_half (s : Finset (Fin n)) : (smaller s).card ≤ n / 2 := by
  have h := card_compl_add_card s
  rw [Fintype.card_fin] at h
  rw [smaller_card]
  omega

theorem smaller_empty (n : ℕ) : smaller (∅ : Finset (Fin n)) = ∅ :=
  if_pos (by simp)

theorem singleton_raw (h5 : 5 ≤ n) (h14 : n ≤ 14) (k : Fin (rounds n)) (hk : k.val < n) :
    raw n k = {⟨k.val, hk⟩} := by
  ext i
  simp [raw, h5, h14, Fin.ext_iff]

theorem singleton_cut (h5 : 5 ≤ n) (h14 : n ≤ 14) (k : Fin (rounds n)) (hk : k.val < n) :
    cut n k = {⟨k.val, hk⟩} := by
  rw [cut, singleton_raw h5 h14 k hk, smaller, if_pos]
  rw [card_compl, card_singleton, Fintype.card_fin]
  omega

theorem singleton_padding (h5 : 5 ≤ n) (h14 : n ≤ 14) (k : Fin (rounds n))
    (hk : n ≤ k.val) : raw n k = ∅ := by
  ext i
  simp [raw, h5, h14, show i.val ≠ k.val by omega]

theorem high_padding (h15 : 15 ≤ n) (h62 : n ≤ 62) (k : Fin (rounds n))
    (hk : 6 ≤ k.val) : raw n k = ∅ := by
  rw [high_bits h15]
  ext i
  have hi : i.val < 2^k.val :=
    lt_of_lt_of_le (by omega : i.val < 2^6) (Nat.pow_le_pow_right (by decide) hk)
  simp [bits, Nat.testBit_lt_two_pow hi]

theorem singleton_cut_padding (h5 : 5 ≤ n) (h14 : n ≤ 14) (k : Fin (rounds n))
    (hk : n ≤ k.val) : cut n k = ∅ := by
  rw [cut, singleton_padding h5 h14 k hk, smaller_empty]

theorem high_cut_padding (h15 : 15 ≤ n) (h62 : n ≤ 62) (k : Fin (rounds n))
    (hk : 6 ≤ k.val) : cut n k = ∅ := by
  rw [cut, high_padding h15 h62 k hk, smaller_empty]

theorem singleton_cap (h5 : 5 ≤ n) (h14 : n ≤ 14) (k : Fin (rounds n)) :
    (cut n k).card ≤ 1 := by
  by_cases hk : k.val < n
  · rw [singleton_cut h5 h14 k hk, card_singleton]
  · rw [singleton_cut_padding h5 h14 k (by omega), card_empty]
    decide

theorem low_cap (h4 : n ≤ 4) (k : Fin (rounds n)) : (cut n k).card ≤ 2 :=
  (smaller_half _).trans (by omega)

theorem high_cap (h15 : 15 ≤ n) (k : Fin (rounds n)) :
    (cut n k).card ≤ 3 * (n / 5) :=
  (smaller_half _).trans (by omega)

theorem three_row_cap (h5 : 5 ≤ n) (k : Fin (rounds n)) :
    (cut n k).card ≤ 3 * (n / 5) := by
  by_cases h14 : n ≤ 14
  · exact (singleton_cap h5 h14 k).trans (by omega)
  · exact high_cap (by omega) k

/-- Two coordinates have the same memberships only if all their digits agree. -/
theorem bits_injective {d : ℕ} (hn : n ≤ 2^d) {i j : Fin n}
    (h : ∀ k < d, i ∈ bits n k ↔ j ∈ bits n k) : i = j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · have hh := h k hk
    simp [bits] at hh
    exact hh
  · have hb := hn.trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hb), Nat.testBit_lt_two_pow (j.isLt.trans_le hb)]

theorem raw_injective (h62 : n ≤ 62) {i j : Fin n}
    (h : ∀ k, i ∈ raw n k ↔ j ∈ raw n k) : i = j := by
  by_cases h4 : n ≤ 4
  · apply bits_injective (d := 2) h4
    intro k hk
    simpa only [low_bits h4] using h ⟨k, by rwa [rounds_low h4]⟩
  have h5 : 5 ≤ n := by omega
  by_cases h14 : n ≤ 14
  · let k : Fin (rounds n) := ⟨i.val, by rw [rounds_main h5]; omega⟩
    have hh := h k
    rw [singleton_raw h5 h14 k i.isLt] at hh
    exact (mem_singleton.mp (hh.mp (mem_singleton.mpr rfl))).symm
  · apply bits_injective (d := 6) (by omega)
    intro k hk
    have h15 : 15 ≤ n := by omega
    simpa only [high_bits h15] using h ⟨k, by rw [rounds_main h5]; omega⟩

theorem raw_separates (h62 : n ≤ 62) {i j : Fin n} (hne : i ≠ j) :
    ∃ k, ¬ (i ∈ raw n k ↔ j ∈ raw n k) := by
  by_contra! h
  exact hne (raw_injective h62 h)

theorem smaller_iff (s : Finset (Fin n)) (i j : Fin n) :
    (i ∈ smaller s ↔ j ∈ smaller s) ↔ (i ∈ s ↔ j ∈ s) := by
  unfold smaller
  split
  · rfl
  · simp only [mem_compl]
    exact ⟨fun h => by simpa using not_congr h, fun h => not_congr h⟩

theorem cut_injective (h62 : n ≤ 62) {i j : Fin n}
    (h : ∀ k, i ∈ cut n k ↔ j ∈ cut n k) : i = j :=
  raw_injective h62 fun k => (smaller_iff _ i j).mp (h k)

theorem separates (h62 : n ≤ 62) {i j : Fin n} (hne : i ≠ j) :
    ∃ k, ¬ (i ∈ cut n k ↔ j ∈ cut n k) := by
  by_contra! h
  exact hne (cut_injective h62 h)

/-! A disjoint realization of the numerical row bound. -/

theorem take_card (s : Finset (Fin n)) (r : ℕ) (hr : r ≤ s.card) :
    ∃ a ⊆ s, a.card = r := by
  induction r generalizing s with
  | zero => exact ⟨∅, empty_subset _, card_empty⟩
  | succ r ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
    obtain ⟨a, ha, he⟩ := ih (s.erase i) (by rw [card_erase_of_mem hi]; omega)
    have hia : i ∉ a := fun h => (mem_erase.mp (ha h)).1 rfl
    exact ⟨insert i a, insert_subset hi (ha.trans (erase_subset _ _)),
      by rw [card_insert_of_not_mem hia, he]⟩

theorem low_rows (h4 : n ≤ 4) (k : Fin (rounds n)) :
    ∃ a b : Finset (Fin n), cut n k = a ∪ b ∧ Disjoint a b ∧ a.card ≤ 1 ∧ b.card ≤ 1 := by
  have hc := low_cap h4 k
  obtain ⟨a, ha, ea⟩ := take_card (cut n k) (min 1 (cut n k).card) (min_le_right _ _)
  refine ⟨a, cut n k \ a, (union_sdiff_of_subset ha).symm, ?_, ea.le.trans (min_le_left _ _), ?_⟩
  · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  · rw [card_sdiff ha, ea]
    omega

theorem split_three (s : Finset (Fin n)) (r : ℕ) (h : s.card ≤ 3*r) :
    ∃ a b c : Finset (Fin n), s = a ∪ (b ∪ c) ∧
      Disjoint a b ∧ Disjoint a c ∧ Disjoint b c ∧
      a.card ≤ r ∧ b.card ≤ r ∧ c.card ≤ r := by
  obtain ⟨a, ha, ea⟩ := take_card s (min r s.card) (min_le_right _ _)
  obtain ⟨b, hb, eb⟩ := take_card (s \ a) (min r (s \ a).card) (min_le_right _ _)
  refine ⟨a, b, (s \ a) \ b, ?_, ?_, ?_, ?_, ea.le.trans (min_le_left _ _),
    eb.le.trans (min_le_left _ _), ?_⟩
  · rw [union_sdiff_of_subset hb, union_sdiff_of_subset ha]
  · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hb hj)).2 hi
  · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_sdiff.mp hj).1).2 hi
  · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  · rw [card_sdiff hb, eb, card_sdiff ha, ea]
    omega

theorem three_rows (h5 : 5 ≤ n) (k : Fin (rounds n)) :
    ∃ a b c : Finset (Fin n), cut n k = a ∪ (b ∪ c) ∧
      Disjoint a b ∧ Disjoint a c ∧ Disjoint b c ∧
      a.card ≤ n/5 ∧ b.card ≤ n/5 ∧ c.card ≤ n/5 :=
  split_three _ _ (three_row_cap h5 k)

/-! Matrix entries only meet the scalars zero and one on either side. -/

section Matrices

variable {R : Type*} [NonAssocSemiring R]

def projector (R : Type*) [NonAssocSemiring R] (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i => if i ∈ s then 1 else 0

theorem projector_empty : projector R (∅ : Finset (Fin n)) = 0 := by
  ext i j
  simp [projector, Matrix.diagonal_apply]

theorem projector_idempotent (s : Finset (Fin n)) :
    projector R s * projector R s = projector R s := by
  unfold projector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem projectors_commute (s t : Finset (Fin n)) :
    Commute (projector R s) (projector R t) := by
  show projector R s * projector R t = projector R t * projector R s
  unfold projector
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

variable (A : Matrix (Fin n) (Fin n) R)

theorem commute_iff_entries (s : Finset (Fin n)) :
    Commute A (projector R s) ↔
      ∀ i j, ¬ (i ∈ s ↔ j ∈ s) → A i j = 0 := by
  constructor
  · intro h i j hij
    have e := congrArg (fun B : Matrix (Fin n) (Fin n) R => B i j) h.eq
    change (A * projector R s) i j = (projector R s * A) i j at e
    rw [projector, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj] at hij e
    · exact e.symm
    · exact e
  · intro h
    show A * projector R s = projector R s * A
    ext i j
    rw [projector, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj]
    · exact (h i j (by simp [hi, hj])).symm
    · exact h i j (by simp [hi, hj])

theorem commute_smaller_iff (s : Finset (Fin n)) :
    Commute A (projector R (smaller s)) ↔ Commute A (projector R s) := by
  simp only [commute_iff_entries, smaller_iff]

theorem entry_zero (h62 : n ≤ 62) (h : ∀ k, Commute A (projector R (cut n k)))
    {i j : Fin n} (hne : i ≠ j) : A i j = 0 := by
  obtain ⟨k, hk⟩ := separates h62 hne
  exact (commute_iff_entries A _).mp (h k) i j hk

theorem diagonal_of_commute (h62 : n ≤ 62) (h : ∀ k, Commute A (projector R (cut n k))) :
    A = Matrix.diagonal (Matrix.diag A) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact entry_zero A h62 h hij

theorem commute_iff_diagonal (h62 : n ≤ 62) :
    (∀ k, Commute A (projector R (cut n k))) ↔ A = Matrix.diagonal (Matrix.diag A) := by
  refine ⟨diagonal_of_commute A h62, ?_⟩
  intro h k
  apply (commute_iff_entries A _).mpr
  intro i j hij
  have hne : i ≠ j := fun e => hij (by rw [e])
  rw [h, Matrix.diagonal_apply_ne _ hne]

theorem raw_commute_iff_diagonal (h62 : n ≤ 62) :
    (∀ k, Commute A (projector R (raw n k))) ↔ A = Matrix.diagonal (Matrix.diag A) := by
  simpa only [cut, commute_smaller_iff] using commute_iff_diagonal A h62

end Matrices

end EffectiveMackeyGleason.CoordinateSchedule
