import Mathlib.Tactic

namespace EMG.Codebook
open Finset

/-- Count shifts whose displacement belongs to a prefix. -/
def hits (k l t : ℕ) := (range k).filter fun j => j*l/k < t

theorem prefix_count {k l t : ℕ} (hk : 0 < k) (hl : 0 < l) (ht : t ≤ l) :
    (hits k l t).card = (t*k + l - 1) / l := by
  have h : hits k l t = range ((t*k+l-1)/l) := by
    ext j
    simp only [hits,mem_filter,mem_range,Nat.div_lt_iff_lt_mul hk]
    conv_rhs => rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hl,Nat.succ_mul]
    have u : j*l < t*k → j < k := fun e =>
      lt_of_mul_lt_mul_right (e.trans_le (by rw [mul_comm t]; exact Nat.mul_le_mul_left _ ht))
        (by omega)
    constructor
    · rintro ⟨_,a⟩
      omega
    · intro a
      exact ⟨u (by omega), by omega⟩
  rw [h,card_range]

theorem prefix_error {k l t : ℕ} (hk : 0 < k) (hl : 0 < l) (ht : t ≤ l) :
    |((hits k l t).card:ℝ)/k - (t:ℝ)/l| ≤ 1/k := by
  let q := (hits k l t).card
  have a : t*k ≤ q*l ∧ q*l ≤ t*k + l := by
    unfold q
    rw [prefix_count hk hl ht]
    have p := Nat.div_mul_le_self (t*k+l-1) l
    have u := Nat.lt_mul_div_succ (t*k+l-1) hl
    rw [mul_add,mul_one,mul_comm l] at u
    omega
  have b : (t:ℝ)*k ≤ (q:ℝ)*l := by exact_mod_cast a.1
  have c : (q:ℝ)*l ≤ (t:ℝ)*k + l := by exact_mod_cast a.2
  have x : (0:ℝ) < k := by exact_mod_cast hk
  have y : (0:ℝ) < l := by exact_mod_cast hl
  change |(q:ℝ)/k - (t:ℝ)/l| ≤ 1/k
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ y x).mpr b))]
  rw [div_sub_div _ _ x.ne' y.ne', div_le_div_iff₀ (mul_pos x y) x]
  nlinarith [mul_le_mul_of_nonneg_right c x.le]

/-- Circular intervals are represented by differences of prefix counts
plus one full turn when the upper endpoint precedes the lower endpoint. -/
theorem circular_error {k l a b : ℕ} (hk : 0 < k) (hl : 0 < l) (ha : a ≤ l) (hb : b ≤ l)
    (turn : ℝ) :
    |(turn + ((hits k l b).card:ℝ)/k - ((hits k l a).card:ℝ)/k) -
      (turn + (b:ℝ)/l - (a:ℝ)/l)| ≤ 2/k := by
  have p := abs_le.mp (prefix_error hk hl ha)
  have q := abs_le.mp (prefix_error hk hl hb)
  rw [abs_le,show (2:ℝ)/k = 1/k + 1/k by ring]
  constructor <;> linarith

end EMG.Codebook
