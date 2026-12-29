import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace EMG.Balanced
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def mark (c : I → Bool) (i j : I) : ℝ := if c i = true ∧ c j = false then 1 else 0

def count (c : I → Bool) (i j : I) : ℝ :=
  ∑ σ : Equiv.Perm I, mark (c ∘ σ) i j

def size (c : I → Bool) := (univ.filter fun i => c i = true).card

omit [Fintype I] in
theorem move_pair {i j k l : I} (a : i ≠ j) (b : k ≠ l) :
    ∃ τ : Equiv.Perm I, τ i = k ∧ τ j = l := by
  let σ := Equiv.swap i k
  have x : σ i = k := Equiv.swap_apply_left _ _
  have y : k ≠ σ j := by rw [← x]; exact σ.injective.ne a
  refine ⟨σ.trans (Equiv.swap (σ j) l),?_,?_⟩
  · simp only [Equiv.trans_apply,x,Equiv.swap_apply_of_ne_of_ne y b]
  · simp

theorem count_eq (c : I → Bool) {i j k l : I} (a : i ≠ j) (b : k ≠ l) :
    count c i j = count c k l := by
  obtain ⟨τ,x,y⟩ := move_pair a b
  unfold count
  rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm I => mark (c ∘ σ) i j)]
  apply sum_congr rfl
  intro σ _
  change mark (c ∘ (σ * τ)) i j = _
  simp only [mark,Function.comp_apply,Equiv.Perm.mul_apply,x,y]

omit [DecidableEq I] in
theorem mark_sum (c : I → Bool) :
    ∑ i, ∑ j, mark c i j = (size c : ℝ)*((Fintype.card I : ℝ) - size c) := by
  have q (i j : I) : mark c i j =
      (if c i then (1:ℝ) else 0) * (1-(if c j then 1 else 0)) := by
    unfold mark
    cases c i <;> cases c j <;> norm_num
  simp only [q,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one,sum_boole,size]

omit [DecidableEq I] in
theorem size_perm (c : I → Bool) (σ : Equiv.Perm I) : size (c ∘ σ) = size c := by
  have t := Equiv.sum_comp σ (fun i => if c i then (1:ℕ) else 0)
  simpa only [size,Function.comp_apply,sum_boole,Nat.cast_id] using t

theorem balanced_exists (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ c : I → Bool, size c = Fintype.card I / 2 := by
  obtain ⟨s,_,h⟩ := exists_subset_card_eq
    (show Fintype.card I / 2 ≤ (univ : Finset I).card by rw [card_univ]; omega)
  refine ⟨fun i => decide (i ∈ s),?_⟩
  have e : (univ.filter fun i => decide (i ∈ s) = true) = s := by ext; simp
  exact (congrArg Finset.card e).trans h

omit [DecidableEq I] in
theorem half_bounds {c : I → Bool} (n : 2 ≤ Fintype.card I)
    (hc : size c = Fintype.card I / 2) :
    (Fintype.card I : ℝ) ≤ 3 * size c ∧ 2 * (size c : ℝ) ≤ Fintype.card I := by
  constructor <;> exact_mod_cast (by omega : _)

theorem count_lower {c : I → Bool} (n : 2 ≤ Fintype.card I)
    (hc : size c = Fintype.card I / 2) (i j : I) (ne : i ≠ j) :
    (Fintype.card (Equiv.Perm I) : ℝ) ≤ 6 * count c i j := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card I)
  have nonneg : 0 ≤ count c i j := sum_nonneg fun _ _ => by unfold mark; split <;> norm_num
  have upper : (∑ a, ∑ b, count c a b) ≤
      ∑ _a : I, ∑ _b : I, count c i j := by
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    by_cases e : a = b
    · subst b
      have z : count c a a = 0 := by
        apply sum_eq_zero
        intro σ _
        simp [mark]
      rwa [z]
    · exact (count_eq c e ne).le
  have total : (∑ a, ∑ b, count c a b) =
      (Fintype.card (Equiv.Perm I) : ℝ) * (size c * ((Fintype.card I : ℝ)-size c)) := by
    unfold count
    simp_rw [show ∀ a, (∑ b, ∑ σ : Equiv.Perm I, mark (c ∘ σ) a b) =
      ∑ σ : Equiv.Perm I, ∑ b, mark (c ∘ σ) a b from fun a => sum_comm]
    rw [sum_comm]
    simp only [mark_sum,size_perm,sum_const,card_univ,nsmul_eq_mul]
  rw [total] at upper
  simp only [sum_const,card_univ,nsmul_eq_mul] at upper
  obtain ⟨a,b⟩ := half_bounds n hc
  have l := mul_le_mul a (show (Fintype.card I : ℝ) ≤ 2*((Fintype.card I:ℝ) - size c)
    by linarith) hn.le (by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos hn hn)
  linarith only [upper,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ)
    (Fintype.card (Equiv.Perm I)))]

def cross (w : I → I → ℝ) (c : I → Bool) := ∑ i, ∑ j, mark c i j * w i j

theorem choose_cut (n : 2 ≤ Fintype.card I) (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ c : I → Bool, size c = Fintype.card I / 2 ∧
      (∑ i, ∑ j, if i = j then 0 else w i j) ≤ 6 * cross w c := by
  obtain ⟨c,hc⟩ := balanced_exists I
  obtain ⟨τ,_,hm⟩ := exists_max_image univ (fun σ : Equiv.Perm I => cross w (c ∘ σ))
    univ_nonempty
  refine ⟨c ∘ τ,(size_perm c τ).trans hc,?_⟩
  have m : (∑ i, ∑ j, count c i j * w i j) ≤
      (Fintype.card (Equiv.Perm I):ℝ)*cross w (c ∘ τ) := by
    unfold count
    simp_rw [sum_mul]
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    exact (sum_le_sum (fun σ _ => hm σ (mem_univ _))).trans
      (by simp only [sum_const,card_univ,nsmul_eq_mul]; exact le_rfl)
  have hp : 0 < (Fintype.card (Equiv.Perm I):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ 6]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 6))
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · rw [mul_zero]
    have a : 0 ≤ count c i j := sum_nonneg fun _ _ => by unfold mark; split <;> norm_num
    exact mul_nonneg (by norm_num) (mul_nonneg a (hw _ _))
  · rename_i ne
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (count_lower n hc i j ne) (hw i j)

end EMG.Balanced
