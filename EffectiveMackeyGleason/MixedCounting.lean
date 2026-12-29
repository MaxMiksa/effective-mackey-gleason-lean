import EffectiveMackeyGleason.MixedPairing

noncomputable section
namespace EMG.TightCharge.Pairing
open Finset
open scoped Classical
variable {n : ℕ}

def multiplicity (S : Finset (Node n)) (A : Finset (Slot n)) : ℕ :=
  ∑ p : Equiv.Perm (Slot n), if pull p S = A then 1 else 0

theorem uniform (S : Finset (Node n)) {A B : Finset (Slot n)} (h : #A = #B) :
    multiplicity S A = multiplicity S B := by
  let e : {i // i ∈ A} ≃ {i // i ∈ B} :=
    Fintype.equivOfCardEq (by simpa using h)
  let r := e.extendSubtype
  have hr (x) : r x ∈ B ↔ x ∈ A := by
    by_cases hx : x ∈ A
    · exact iff_of_true (e.extendSubtype_mem x hx) hx
    · exact iff_of_false (e.extendSubtype_not_mem x hx) hx
  unfold multiplicity
  refine Fintype.sum_equiv (Equiv.mulRight r⁻¹) _ _ ?_
  intro p
  have he : pull (p * r⁻¹) S = B ↔ pull p S = A := by
    rw [Finset.ext_iff, Finset.ext_iff, ← r.forall_congr_right]
    simp only [mem_pull, Equiv.Perm.mul_apply, Equiv.Perm.inv_apply_self, hr]
  change (if pull p S = A then 1 else 0 : ℕ) = if pull (p * r⁻¹) S = B then 1 else 0
  simp only [he]

def layer (n d : ℕ) := powersetCard d (univ : Finset (Slot n))

theorem count_test (S : Finset (Node n)) (g : Finset (Slot n) → ℕ) :
    (∑ p : Equiv.Perm (Slot n), g (pull p S)) =
      multiplicity S (blocks S) * ∑ A ∈ layer n #(blocks S), g A := by
  rw [mul_sum]
  calc
    _ = ∑ p : Equiv.Perm (Slot n), ∑ A ∈ layer n #(blocks S),
        (if pull p S = A then 1 else 0) * g A := by
      refine sum_congr rfl fun p _ => ?_
      have hm : pull p S ∈ layer n #(blocks S) := by
        simp [layer, pull]
      simp [ite_mul, hm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun A ha => ?_
      rw [← sum_mul, ← uniform S (mem_powersetCard.mp ha).2]
      rfl

theorem normalization (S : Finset (Node n)) :
    multiplicity S (blocks S) * (12*n).choose #(blocks S) =
      Fintype.card (Equiv.Perm (Slot n)) := by
  have hc : Fintype.card (Slot n) = 12*n := by simp [Slot, Edge]; omega
  simpa [layer, card_powersetCard, hc] using (count_test S (fun _ => 1)).symm

def failures (n d j : ℕ) := (layer n d).filter fun A => boundary A < j

def small (n : ℕ) := (univ : Finset (Finset (Node n))).filter fun S => #S ≤ #Sᶜ

theorem union_bound
    (h : (∑ S ∈ small n, multiplicity S (blocks S) * #(failures n #(blocks S) #S)) <
      Fintype.card (Equiv.Perm (Slot n))) : Nonempty (Mixed n) := by
  by_contra hn
  let bad := fun (p : Equiv.Perm (Slot n)) (S : Finset (Node n)) =>
    if boundary (pull p S) < #S then 1 else (0 : ℕ)
  have one (p : Equiv.Perm (Slot n)) : 1 ≤ ∑ S ∈ small n, bad p S := by
    have hf : ¬ ∀ S : Finset (Node n), #S ≤ #Sᶜ → #S ≤ boundary (pull p S) :=
      fun hp => hn (construct p hp)
    push_neg at hf
    obtain ⟨S, hs, hb⟩ := hf
    have hm : S ∈ small n := by simp [small, hs]
    exact le_trans (by simp [bad, hb] : 1 ≤ bad p S)
      (single_le_sum (fun _ _ => Nat.zero_le _) hm)
  apply not_le_of_gt h
  calc
    _ = ∑ _p : Equiv.Perm (Slot n), (1 : ℕ) := by simp
    _ ≤ ∑ p : Equiv.Perm (Slot n), ∑ S ∈ small n, bad p S :=
      sum_le_sum fun p _ => one p
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [failures, card_filter]
      exact count_test S (fun A => if boundary A < #S then 1 else 0)

end EMG.TightCharge.Pairing
