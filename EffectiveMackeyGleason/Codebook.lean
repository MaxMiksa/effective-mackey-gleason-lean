import Mathlib.Tactic

namespace EMG.Codebook
open Finset

abbrev Word := Finset (Fin 7)

def weight (S : Finset Word) (j : Fin 7) := (S.filter fun w => j ∈ w).card

/-- Each new complementary pair contributes one to every column. -/
theorem extend_pairs (S : Finset Word) (m : ℕ) (h : 2 * S.card + 2 * m ≤ 128) :
    ∃ T : Finset Word, (T.card = S.card + 2*m ∧ S ⊆ T ∧ ∀ x ∈ T, x ∉ S → xᶜ ∈ T) ∧
      ∀ j, weight T j = weight S j + m := by
  induction m with
  | zero => exact ⟨S, ⟨by simp, Subset.rfl, fun _ h e => (e h).elim⟩, by simp⟩
  | succ m ih =>
    obtain ⟨T,ht,hw⟩ := ih (by omega)
    -- Choose outside both the current set and its reflection.
    have bound : (T ∪ T.image (fun w => wᶜ)).card ≤ 2*S.card + 2*m := by
      have hsub : T ∪ T.image (fun w => wᶜ) ⊆ T ∪ S.image (fun w => wᶜ) := by
        intro x hx
        rcases mem_union.mp hx with a | a
        · exact mem_union_left _ a
        obtain ⟨y,hy,rfl⟩ := mem_image.mp a
        by_cases e : y ∈ S
        · exact mem_union_right _ (mem_image_of_mem _ e)
        exact mem_union_left _ (ht.2.2 y hy e)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        ((Nat.add_le_add_left card_image_le _).trans (by rw [ht.1]; omega)))
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T ∪ T.image (fun w => wᶜ))ᶜ.card by
      rw [card_compl, Fintype.card_finset, Fintype.card_fin]; omega)
    have a : x ∉ T := fun e => mem_compl.mp hx (mem_union_left _ e)
    have b : xᶜ ∉ T := by
      intro e
      exact mem_compl.mp hx (mem_union_right _ (mem_image.mpr ⟨xᶜ,e,compl_compl x⟩))
    have ne : x ≠ xᶜ := by
      intro e
      have z := mem_compl (s := x) (a := (0 : Fin 7))
      rw [← e] at z
      tauto
    refine ⟨insert x (insert xᶜ T), ⟨?_,?_,?_⟩, ?_⟩
    · rw [card_insert_of_not_mem (by simp [a,ne]), card_insert_of_not_mem b, ht.1]
      omega
    · exact ht.2.1.trans ((subset_insert _ _).trans (subset_insert _ _))
    · intro y hy hy'
      rcases mem_insert.mp hy with rfl | hy
      · simp
      rcases mem_insert.mp hy with rfl | hy
      · simp
      exact mem_insert_of_mem (mem_insert_of_mem (ht.2.2 y hy hy'))
    · intro j
      rw [← Nat.add_assoc, ← hw]
      unfold weight
      by_cases e : j ∈ x
      · simp [filter_insert, e, a]
      · simp [filter_insert, e, b]


def reserve : ℕ → Finset Word
  | 0 => ∅
  | 1 => {∅}
  | 2 => {{0}, {1}, {2}, {3,4,5,6}}
  | 3 => {{0}, {1}, {2}, {3}, {4,5,6}}
  | 4 => {{0}, {1}, {2}, {3}, {4}, {5,6}}
  | 5 => {{0}, {1}, {2}, {3}, {4}, {5}, {6}}
  | _ => ∅

theorem reserve_spec (r : ℕ) (hr : r < 6) :
    (reserve r).card = (if r < 2 then r else r + 2) ∧
    ∀ j, weight (reserve r) j = if r < 2 then 0 else 1 := by
  interval_cases r <;> constructor
  all_goals decide

theorem small_words (n : ℕ) (hn : 5 ≤ n) (hn' : n ≤ 8) :
    ∃ S : Finset Word, S.card = n ∧ ∀ j, weight S j ≤ 1 := by
  interval_cases n
  · exact ⟨{∅, {0}, {1}, {2}, {3}}, by decide, by intro j; fin_cases j <;> decide⟩
  · exact ⟨{∅, {0}, {1}, {2}, {3}, {4}}, by decide, by intro j; fin_cases j <;> decide⟩
  · exact ⟨{∅, {0}, {1}, {2}, {3}, {4}, {5}}, by decide, by intro j; fin_cases j <;> decide⟩
  · exact ⟨{∅, {0}, {1}, {2}, {3}, {4}, {5}, {6}}, by decide, by intro j; fin_cases j <;> decide⟩

theorem balanced_words (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 123) :
    ∃ S : Finset Word, S.card = n ∧ ∀ j, weight S j = 3 * (n / 6) := by
  let S := reserve (n % 6)
  obtain ⟨hs,hw⟩ := reserve_spec (n % 6) (by omega)
  change S.card = _ at hs
  let m := (n - S.card) / 2
  have h : 2 * S.card + 2 * m ≤ 128 ∧ S.card + 2*m = n ∧
      (if n % 6 < 2 then 0 else 1) + m = 3 * (n / 6) := by
    unfold m
    split_ifs at * <;> omega
  obtain ⟨T,ht,htw⟩ := extend_pairs S m h.1
  refine ⟨T,ht.1.trans h.2.1,fun j => ?_⟩
  rw [htw, show weight S j = _ from hw j]
  exact h.2.2


def Separated {n : ℕ} (C : Fin 7 → Finset (Fin n)) :=
  ∀ i j, i ≠ j → ∃ k, ¬ (i ∈ C k ↔ j ∈ C k)

/-- Seven cuts distinguish all coordinates, with exact column weights
above order eight and singleton cuts below. -/
theorem seven_cuts {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 123) :
    ∃ C : Fin 7 → Finset (Fin n), Separated C ∧ ∀ j,
      (C j).card ≤ 3 * (n / 5) ∧
      ((C j).card ≤ 1 ∨ (C j).card % 3 = 0 ∨ (n - (C j).card) % 3 = 0) ∧
      (if n ≤ 8 then (C j).card ≤ 1 else (C j).card = 3 * (n / 6)) := by
  obtain ⟨S,hs,hw⟩ : ∃ S : Finset Word, S.card = n ∧ ∀ j,
      if n ≤ 8 then weight S j ≤ 1 else weight S j = 3 * (n / 6) := by
    by_cases h : n ≤ 8
    · simpa only [if_pos h] using small_words n lo h
    · simpa only [if_neg h] using balanced_words n (by omega) hi
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hs])).symm
  let C := fun j : Fin 7 => univ.filter fun i : Fin n => j ∈ (e i).val
  refine ⟨C,?_,fun j => ?_⟩
  · intro i j h
    by_contra! he
    apply h
    apply e.injective
    apply Subtype.ext
    ext k
    simpa [C] using he k
  · have hc : (C j).card = weight S j := by
      unfold C weight
      rw [card_filter, card_filter, e.sum_comp (fun w => if j ∈ w.val then 1 else 0),
        univ_eq_attach, sum_attach S (fun w => if j ∈ w then 1 else 0)]
    rw [hc]
    specialize hw j
    refine ⟨?_,?_,hw⟩ <;> split at hw <;> omega

theorem singleton_rows {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 8) :
    let r := (n - 1 + 2) / 3
    n - 1 ≤ 3*r ∧ n - 1 - r ≥ 2 ∧ r ≤ 3 := by
  dsimp
  omega

end EMG.Codebook
