import EffectiveMackeyGleason.JointData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! Reading the integer certificate as inequalities on the physical mesh. -/

namespace EffectiveMackeyGleason.Joint

theorem accumulate_zero {f : ℕ → ℕ} {n : ℕ} (h : accumulate f n = 0) :
    ∀ i < n, f i = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [accumulate, Nat.add_eq] at h
    intro i hi
    by_cases he : i = n
    · subst i
      omega
    · exact ih (by omega) i (by omega)

set_option maxRecDepth 4096 in
theorem initial_grid (j : ℕ) (hj : j ≤ 512) :
    value grid0 j = 4096 * j * (512-j) := by
  have initialSum : accumulate (fun i => initialError i grid0) 513 = 0 := rfl
  have h := accumulate_zero initialSum j (by omega)
  simp only [initialError, distance, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at h
  omega

theorem larger_eq (x y : ℕ) : larger x y = max x y := by
  simp only [larger, Nat.add_eq, Nat.sub_eq]
  omega

theorem distance_zero {x y : ℕ} (h : distance x y = 0) : x = y := by
  simp only [distance, Nat.add_eq, Nat.sub_eq] at h
  omega

variable {g d v h p : ℕ}

theorem Certified.row (s : Certified g d v h p) (i : ℕ) (hi : i ≤ 512) :
    value v i = endpoint g d i ∧ 0 < price d (min i 511) ∧
    value h i = compress v (min i (512-i)) ∧ value h i ≤ p := by
  have e := s.1 i (by omega) (by omega)
  simp only [rowError, Nat.add_eq, Nat.sub_eq, Nat.add_eq_zero, Nat.sub_eq_zero_iff_le] at e
  exact ⟨distance_zero e.1, e.2.1, distance_zero e.2.2.1, e.2.2.2⟩

theorem Certified.common (s : Certified g d v h p) (i : ℕ) (hi : i < 512) :
    1 ≤ price d i ∧ price d i ≤ 511 ∧
    bound g i (price d i) ≤ value v i ∧
    bound g (i+1) (price d i) ≤ value v (i+1) := by
  obtain ⟨hl, ht, _⟩ := s.row i (by omega)
  have hr := (s.row (i+1) (by omega)).1
  have hm : Nat.min i 511 = i := min_eq_left (by omega)
  rw [show min i 511 = i from hm] at ht
  rw [hl, hr, endpoint, endpoint, larger_eq, larger_eq, hm, Nat.sub_eq,
    Nat.sub_eq, Nat.add_sub_cancel]
  exact ⟨ht, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 512)),
    le_max_right _ _, le_max_left _ _⟩

theorem Certified.symmetric (s : Certified g d v h p) (j : ℕ) (hj : j ≤ 512) :
    value h (512-j) = value h j := by
  rw [(s.row _ (by omega : 512-j ≤ 512)).2.2.1, (s.row j hj).2.2.1,
    Nat.sub_sub_self hj, min_comm]

theorem Certified.peak (s : Certified g d v h p) :
    value h 256 = p ∧ ∀ j ≤ 512, value h j ≤ p :=
  ⟨s.2, fun j hj => (s.row j hj).2.2.2⟩

theorem Certified.left (s : Certified g d v h p) (j : ℕ) (hj : j ≤ 256) :
    value h j = compress v j := by
  rw [(s.row j (by omega)).2.2.1, min_eq_left (by omega)]

theorem Certified.even (s : Certified g d v h p) (j : ℕ) (hj : j ≤ 256) :
    value v (2*j) ≤ value h j := by
  rw [s.left j hj]
  exact Nat.le_add_right _ _

theorem Certified.chord (s : Certified g d v h p) (j : ℕ) (hj : j < 256) :
    2 * value v (2*j+1) ≤ value h j + value h (j+1) := by
  rw [s.left j (by omega), s.left (j+1) (by omega)]
  simp only [compress, Nat.mul_eq, Nat.add_eq, larger_eq, if_neg (show j ≠ 256 by omega),
    if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel, show 2*(j+1) = 2*j+2 by omega]
  have e : 2 * value v (2*j+1) ≤ value v (2*j) + value v (2*j+2) + 2*correction v j := by
    change 2 * value v (2*j+1) ≤ value v (2*j) + value v (2*j+2) +
      2*(value v (2*j+1) - (value v (2*j) + value v (2*j+2))/2)
    omega
  omega

end EffectiveMackeyGleason.Joint
