import EffectiveMackeyGleason.MixedCounting

noncomputable section
namespace EMG.TightCharge.Pairing
open Finset
variable {n : ℕ}

def pattern (A : Finset (Slot n)) (e : Edge n) : Bool × Bool :=
  (decide (Sum.inl e ∈ A), decide (Sum.inr e ∈ A))

theorem pattern_injective : Function.Injective (pattern (n := n)) := by
  intro A B h
  ext i
  cases i with
  | inl e => simpa [pattern] using congrArg Prod.fst (congrFun h e)
  | inr e => simpa [pattern] using congrArg Prod.snd (congrFun h e)

def weight (z t : ℝ) (b : Bool × Bool) :=
  (if b.1 then z else 1) * (if b.2 then z else 1) * (if b.1 = b.2 then 1 else t)

theorem weight_product (A : Finset (Slot n)) (z t : ℝ) :
    (∏ e, weight z t (pattern A e)) = z ^ #A * t ^ boundary A := by
  have hc : #A = ∑ i : Slot n, if i ∈ A then 1 else 0 := by
    rw [← card_filter]
    simp
  rw [hc, Fintype.sum_sum_type, pow_add, boundary, ← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  by_cases a : Sum.inl e ∈ A <;> by_cases b : Sum.inr e ∈ A <;>
    simp [weight, pattern, a, b]

theorem partition_sum (n : ℕ) (z t : ℝ) :
    (∑ f : Edge n → Bool × Bool, ∏ e, weight z t (f e)) =
      (1 + 2*z*t + z^2) ^ (6*n) := by
  have h : (∑ b : Bool × Bool, weight z t b) = 1 + 2*z*t + z^2 := by
    simp [Fintype.sum_prod_type, Fintype.sum_bool, weight]
    ring
  rw [← Fintype.prod_sum (fun (_ : Edge n) (b : Bool × Bool) => weight z t b)]
  simp [h, Edge]

theorem failure_estimate (n d j : ℕ) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (#(failures n d j) : ℝ) * (z ^ d * t ^ (j-1)) ≤ (1 + 2*z*t + z^2) ^ (6*n) := by
  let F := fun f : Edge n → Bool × Bool => ∏ e, weight z t (f e)
  rw [← partition_sum]
  calc
    _ = ∑ _A ∈ failures n d j, z ^ d * t ^ (j-1) := by simp
    _ ≤ ∑ A ∈ failures n d j, F (pattern A) := by
      apply sum_le_sum
      intro A ha
      obtain ⟨hm,hb⟩ := mem_filter.mp ha
      dsimp only [F]
      rw [weight_product, (mem_powersetCard.mp hm).2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht hu (by omega)) (by positivity)
    _ = ∑ f ∈ (failures n d j).image pattern, F f :=
      (sum_image pattern_injective.injOn).symm
    _ ≤ ∑ f, F f := by
      apply sum_le_univ_sum_of_nonneg
      intro f
      apply prod_nonneg
      intro e _
      unfold weight
      split_ifs <;> positivity

end EMG.TightCharge.Pairing
