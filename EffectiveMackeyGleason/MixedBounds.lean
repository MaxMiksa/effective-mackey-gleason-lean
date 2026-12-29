import EffectiveMackeyGleason.MixedWeights

noncomputable section
namespace EMG.TightCharge.Pairing
open Finset
variable {n : ℕ}

theorem size_bounds (S : Finset (Node n)) :
    5 * #S ≤ #(blocks S) ∧ #(blocks S) ≤ 7 * #S := by
  rw [block_size]
  have h (v : Node n) : 5 ≤ degree v ∧ degree v ≤ 7 := by
    cases v <;> simp [degree]
  constructor
  · simpa [mul_comm] using sum_le_sum (s := S) (fun v _ => (h v).1)
  · simpa [mul_comm] using sum_le_sum (s := S) (fun v _ => (h v).2)

theorem small_iff (S : Finset (Node n)) : S ∈ small n ↔ #S ≤ n := by
  have h := card_le_univ S
  simp only [Node, Fintype.card_sum, Fintype.card_fin] at h
  simp only [small, mem_filter, mem_univ, true_and, card_compl, Node,
    Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_sizes (u : ℕ → ℝ) :
    (∑ S ∈ small n, u #S) = ∑ j ∈ range (n+1), ((2*n).choose j : ℝ) * u j := by
  have hm : ∀ S ∈ small n, #S ∈ range (n+1) :=
    fun S hs => mem_range.mpr (Nat.lt_succ_of_le ((small_iff S).mp hs))
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : ((small n).filter fun S => #S = j) =
      powersetCard j (univ : Finset (Node n)) := by
    ext S
    simp only [mem_filter, small_iff, mem_powersetCard, subset_univ, true_and]
    omega
  rw [he]
  have hc : Fintype.card (Node n) = 2*n := by simp [Node, two_mul]
  rw [sum_congr rfl (fun S hs => congrArg u (mem_powersetCard.mp hs).2)]
  simp [card_powersetCard, hc]

theorem scalar_bound (u : ℕ → ℝ) (hu : 0 ≤ u 0)
    (total : (∑ j ∈ range (n+1), ((2*n).choose j : ℝ) * u j) < 1)
    (bound : ∀ j d : ℕ, 0 < j → j ≤ n → 5*j ≤ d → d ≤ 7*j →
      (#(failures n d j) : ℝ) ≤ ((12*n).choose d : ℝ) * u j) :
    Nonempty (Mixed n) := by
  apply union_bound
  let M := Fintype.card (Equiv.Perm (Slot n))
  have hm : 0 < (M : ℝ) := by unfold M; positivity
  have h : (∑ S ∈ small n, (multiplicity S (blocks S) : ℝ) *
      (#(failures n #(blocks S) #S) : ℝ)) < (M : ℝ) := by
    calc
      _ ≤ ∑ S ∈ small n, (M : ℝ) * u #S := by
        apply sum_le_sum
        intro S hs
        by_cases hz : #S = 0
        · simp [hz, failures, mul_nonneg hm.le hu]
        have b := bound #S #(blocks S) (Nat.pos_of_ne_zero hz) ((small_iff S).mp hs)
          (size_bounds S).1 (size_bounds S).2
        have hc : (multiplicity S (blocks S) : ℝ) * ((12*n).choose #(blocks S) : ℝ) = M :=
          by exact_mod_cast normalization S
        exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans_eq
          (by rw [← mul_assoc, hc])
      _ < _ := by rw [← mul_sum, sum_sizes]; exact mul_lt_of_lt_one_right hm total
  exact_mod_cast h

theorem exponential_bound (u : ℕ → ℝ) (hu : 0 ≤ u 0)
    (total : (∑ j ∈ range (n+1), ((2*n).choose j : ℝ) * u j) < 1)
    (bound : ∀ j d : ℕ, 0 < j → j ≤ n → 5*j ≤ d → d ≤ 7*j →
      ∃ z t : ℝ, 0 < z ∧ 0 < t ∧ t ≤ 1 ∧
        (1 + 2*z*t + z^2) ^ (6*n) ≤
          ((12*n).choose d : ℝ) * u j * (z ^ d * t ^ (j-1))) :
    Nonempty (Mixed n) := by
  apply scalar_bound u hu total
  intro j d hj hjn hd he
  obtain ⟨z,t,hz,ht,ht',h⟩ := bound j d hj hjn hd he
  exact le_of_mul_le_mul_right ((failure_estimate n d j hz.le ht.le ht').trans h)
    (by positivity)

end EMG.TightCharge.Pairing
