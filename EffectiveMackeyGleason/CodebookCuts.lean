import EffectiveMackeyGleason.Codebook

import EffectiveMackeyGleason.MatrixMatching

namespace EMG.Codebook
open Finset Matrix
variable {n : ℕ}

def projector (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => if i ∈ S then 1 else 0

theorem projector_properties (S : Finset (Fin n)) :
    (projector S).IsHermitian ∧ projector S * projector S = projector S ∧
      (projector S).trace = (S.card : ℂ) := by
  constructor
  · simp [projector, IsHermitian, Function.comp_def]
  constructor
  · rw [projector, diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    split <;> simp
  · simp [projector, Matrix.trace]

theorem simultaneous (S T : Finset (Fin n)) : Commute (projector S) (projector T) := by
  unfold Commute SemiconjBy projector
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  exact mul_comm _ _

theorem diagonal_of_separated {C : Fin 7 → Finset (Fin n)} (h : Separated C)
    (A : Matrix (Fin n) (Fin n) ℂ) (ha : ∀ j, Commute A (projector (C j))) :
    A = diagonal (diag A) := by
  ext i k
  by_cases e : i = k
  · subst k
    simp
  rw [diagonal_apply_ne _ e]
  obtain ⟨j,hj⟩ := h i k e
  have t := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i k) (ha j).eq
  by_cases a : i ∈ C j
  · have b : k ∉ C j := fun b => hj (iff_of_true a b)
    simpa [projector,a,b] using t.symm
  · have b : k ∈ C j := by by_contra b; exact hj (iff_of_false a b)
    simpa [projector,a,b] using t

theorem choose_row {s : Finset (Fin n)} {a : ℕ} (h : a ≤ s.card) :
    ∃ A ⊆ s, A.card = a := by
  induction a generalizing s with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ a ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨A,ha,ea⟩ := ih (s := s.erase i) (by rw [card_erase_of_mem hi]; omega)
    have ne : i ∉ A := fun e => (mem_erase.mp (ha e)).1 rfl
    exact ⟨insert i A,insert_subset hi (ha.trans (erase_subset _ _)),
      by rw [card_insert_of_not_mem ne,ea]⟩

theorem three_rows (S : Finset (Fin n)) {a b c : ℕ} (h : S.card = a+b+c) :
    ∃ A B C : Finset (Fin n), S = A ∪ (B ∪ C) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A.card = a ∧ B.card = b ∧ C.card = c := by
  obtain ⟨A,ha,ea⟩ := choose_row (s := S) (show a ≤ S.card by omega)
  obtain ⟨B,hb,eb⟩ := choose_row (s := S \ A)
    (show b ≤ (S \ A).card by rw [card_sdiff ha,ea]; omega)
  refine ⟨A,B,(S \ A) \ B,?_,?_,?_,?_,ea,eb,?_⟩
  · rw [union_sdiff_of_subset hb, union_sdiff_of_subset ha]
  · exact disjoint_left.mpr fun _ i j => (mem_sdiff.mp (hb j)).2 i
  · exact disjoint_left.mpr fun _ i j => (mem_sdiff.mp (mem_sdiff.mp j).1).2 i
  · exact disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i
  · rw [card_sdiff hb,eb,card_sdiff ha,ea]; omega


/-- Split the larger side of a singleton cut, and the indicated side
of every balanced cut. The row sizes differ by at most one. -/
theorem schedule {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 123) :
    ∃ C : Fin 7 → Finset (Fin n), Separated C ∧ ∀ j,
      let S := if n ≤ 8 ∧ (C j).card = 1 then (C j)ᶜ else C j
      ∃ A B D : Finset (Fin n), S = A ∪ (B ∪ D) ∧
        Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
        A.card ≤ B.card ∧ B.card ≤ D.card ∧ D.card ≤ A.card + 1 ∧
        (if n ≤ 8 then 2 ≤ n - 1 - D.card else
          A.card = n / 6 ∧ B.card = n / 6 ∧ D.card = n / 6 ∧ D.card ≤ n / 5) := by
  obtain ⟨C,hc,h⟩ := seven_cuts lo hi
  refine ⟨C,hc,fun j => ?_⟩
  let S := if n ≤ 8 ∧ (C j).card = 1 then (C j)ᶜ else C j
  have t := (h j).2.2
  obtain ⟨A,B,D,eq,ab,ad,bd,a,b,d⟩ :=
    three_rows S (a := S.card/3) (b := (S.card+1)/3) (c := (S.card+2)/3) (by omega)
  refine ⟨A,B,D,eq,ab,ad,bd,by omega,by omega,by omega,?_⟩
  unfold S at a b d
  split_ifs at * <;> (try simp only [card_compl,Fintype.card_fin] at *) <;> omega

end EMG.Codebook
