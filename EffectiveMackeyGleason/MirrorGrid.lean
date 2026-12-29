import EffectiveMackeyGleason.MirrorCells
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Exact rational mirror envelope on the 512 by 512 mesh.

The definitions of the ordinate and cost do not use witness data.
The reflection proof identifies the checked integers with the least
upper cube roots and with the three branches of the integrated hinge.
-/

namespace EffectiveMackeyGleason.MirrorGrid

open Finset

theorem exists_cube (x : ℕ) : ∃ n : ℕ, x ≤ n^3 :=
  ⟨x, Nat.le_self_pow (by decide) x⟩

/-- Least integer whose cube majorizes the input. -/
def cubeUp (x : ℕ) := Nat.find (exists_cube x)

theorem cubeUp_spec (x : ℕ) : x ≤ cubeUp x ^ 3 :=
  Nat.find_spec (exists_cube x)

theorem cubeUp_min {x n : ℕ} (h : x ≤ n^3) : cubeUp x ≤ n :=
  Nat.find_min' (exists_cube x) h

def T (j : ℕ) : ℚ := (t j : ℚ) / L

def Y (j i : ℕ) : ℚ :=
  ((cubeUp (a j i) : ℚ) + cubeUp (b j i)) / (2 * scale)

def J (s w : ℚ) : ℚ :=
  if s ≤ w then 0 else if 0 ≤ w then (s-w)^2 / (2*s) else s/2-w

/-- The summand at index i uses the edge from i to i+1. -/
def cost (j : ℕ) : ℚ :=
  1 + T j / (2*m) +
    (∑ i ∈ range 511, J (T j) (m * (Y j i - Y j (i+1)))) / m -
    61 * T j * m / (124 * (m + (j : ℚ) + 1))

theorem cubeUp_lower {x : ℕ} (hx : 0 < x) : (cubeUp x - 1)^3 < x := by
  by_contra! h
  have hzero : cubeUp x = 0 := by
    have := cubeUp_min h
    omega
  have := cubeUp_spec x
  rw [hzero] at this
  exact (not_lt.mpr this) hx

theorem cubeUp_cube (n : ℕ) : cubeUp (n^3) = n :=
  Nat.le_antisymm (cubeUp_min le_rfl)
    ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (cubeUp_spec _))

/-- Clearing the two factors and scaling each ordinate by m^4 gives the
integer radicands below. -/
theorem Y_formula (j i : ℕ) :
    Y j i =
      ((cubeUp (((m+i)*(m^2-j*i)*m^3)^2) : ℚ) +
        cubeUp (((m-i)*(m^2+(j+1)*i)*m^3)^2)) / (2 * (↑(m^4 : ℕ) : ℚ)) := by
  simp only [Y, a, b, sq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, pow_two]
  rfl

theorem Y_zero (j : ℕ) : Y j 0 = 1 := by
  have ha : a j 0 = scale^3 := by
    simp only [a, Nat.mul_eq, Nat.sub_eq, Nat.add_eq, mul_zero, Nat.sub_zero, add_zero]
    rfl
  have hb : b j 0 = scale^3 := by
    simp only [b, Nat.mul_eq, Nat.sub_eq, Nat.add_eq, mul_zero, Nat.sub_zero, add_zero]
    rfl
  rw [Y, ha, hb, cubeUp_cube]
  norm_num [scale]

theorem max_scale (u v : ℚ) :
    max u v / 51200 = max (u/51200) (v/51200) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right ((div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 51200)).mpr h)]
  · rw [max_eq_left h, max_eq_left ((div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 51200)).mpr h)]

/-- The natural subtraction in the integer slope only truncates a branch
that is already dominated by the constant candidate. -/
theorem T_formula (j : ℕ) :
    T j = max (1.4 - 2.8 * (j : ℚ) / 512)
      (max 0.84 (0.57 + 0.54 * (j : ℚ) / 512)) := by
  unfold T t L
  simp only [Nat.cast_max, Nat.cast_ofNat, max_scale]
  have he : max (43008 / (51200 : ℚ)) (↑(29184 + 54*j : ℕ) / (51200 : ℚ)) =
      max 0.84 (0.57 + 0.54 * (j : ℚ) / 512) := by
    congr 1
    · norm_num
    · push_cast
      ring
  rw [he]
  by_cases hj : 280*j ≤ 71680
  · rw [Nat.cast_sub hj]
    push_cast
    congr 1
    ring
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hj), Nat.cast_zero, zero_div,
      max_eq_right (le_trans (by norm_num : (0:ℚ) ≤ 0.84) (le_max_left _ _))]
    have hq : (71680 : ℚ) < 280 * (j : ℚ) := by exact_mod_cast Nat.lt_of_not_ge hj
    exact (max_eq_right (le_trans (by linarith : 1.4 - 2.8 * (j : ℚ) / 512 ≤ 0.84)
      (le_max_left _ _))).symm

theorem block_sum (f : ℕ → ℕ) (n i : ℕ) :
    block f n i = ∑ k ∈ range (2^n), f (2^n*i + k) := by
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    rw [block, Nat.add_eq, ih, ih, pow_succ, mul_two, sum_range_add]
    simp only [Nat.add_eq, add_mul, mul_add, mul_one, add_assoc]

theorem block_all (f : ℕ → ℕ) :
    block f 9 0 = ∑ i ∈ range 512, f i := by
  simpa using block_sum f 9 0

theorem err_root {x r : ℕ} (h : err x r = 0) : r = cubeUp x := by
  simp only [err, cube, sq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq,
    Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le] at h
  have hi : x ≤ r^3 := by simpa [pow_succ] using h.1
  apply Nat.le_antisymm _ (cubeUp_min hi)
  by_contra! hlt
  have hle : x ≤ (r-1)^3 :=
    (cubeUp_spec x).trans (Nat.pow_le_pow_left (by omega) 3)
  simp only [pow_succ, pow_zero, one_mul] at hle
  omega

theorem read_height {j d : ℕ} (h : error j d = 0) (i : ℕ) (hi : i < 512) :
    Y j i = (y d i : ℚ) / (2 * scale) := by
  rw [error, block_all, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  have he := h i (mem_range.mpr hi)
  rw [Nat.add_eq, Nat.add_eq_zero_iff] at he
  rw [Y, y, Nat.add_eq, Nat.cast_add, err_root he.1, err_root he.2]

theorem total_sum (j d : ℕ) :
    total j d = ∑ i ∈ range 511, term j d i := by
  rw [total, Nat.sub_eq, block_all, show 512 = 511+1 by rfl, sum_range_succ,
    Nat.add_sub_cancel]

theorem t_pos (j : ℕ) : 0 < t j :=
  lt_of_lt_of_le (by decide : 0 < 43008) ((le_max_left _ _).trans (le_max_right _ _))

theorem T_pos (j : ℕ) : 0 < T j := by
  exact div_pos (Nat.cast_pos.mpr (t_pos j)) (Nat.cast_pos.mpr (by decide : 0 < L))

theorem P_pos (j : ℕ) : 0 < P j :=
  Nat.mul_pos (by decide) (t_pos j)

theorem hinge (p u z : ℕ) (D : ℚ) (hp : 0 < p) (hd : 0 < D) :
    J (p / D) (((u : ℚ) - z) / D) =
      (↑(((p+z-u)^2 - (z-u)^2 : ℕ)) : ℚ) / (2*p*D) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hs : (z-u)^2 ≤ (p+z-u)^2 :=
    Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_add_left _ _) _) _
  rw [Nat.cast_sub hs, Nat.cast_pow, Nat.cast_pow, J]
  simp only [div_le_div_iff_of_pos_right hd]
  by_cases hu : p + z ≤ u
  · have hq : (p : ℚ) + z ≤ u := by exact_mod_cast hu
    rw [if_pos (by linarith), Nat.sub_eq_zero_of_le hu,
      Nat.sub_eq_zero_of_le (show z ≤ u by omega)]
    simp
  have hq : (u : ℚ) < p + (z : ℚ) := by exact_mod_cast Nat.lt_of_not_ge hu
  rw [if_neg (by linarith), Nat.cast_sub (le_of_not_ge hu), Nat.cast_add]
  by_cases hz : z ≤ u
  · have hzu : (z : ℚ) ≤ u := by exact_mod_cast hz
    rw [if_pos (div_nonneg (sub_nonneg.mpr hzu) hd.le), Nat.sub_eq_zero_of_le hz,
      Nat.cast_zero]
    field_simp
    ring
  · have huz : (u : ℚ) < z := by exact_mod_cast Nat.lt_of_not_ge hz
    rw [if_neg (not_le.mpr ((div_lt_iff₀ hd).mpr (by rw [zero_mul]; exact sub_neg.mpr huz))),
      Nat.cast_sub (le_of_not_ge hz)]
    field_simp
    ring

private def denom : ℚ := 2 * scale * L

theorem T_eq (j : ℕ) : T j = P j / denom := by
  unfold T P denom scale L
  rw [Nat.mul_eq, Nat.cast_mul]
  norm_num
  ring

theorem Y_eq {j d : ℕ} (h : error j d = 0) (i : ℕ) (hi : i < 512) :
    (m : ℚ) * Y j i = v d i / denom := by
  rw [read_height h i hi, v, Nat.mul_eq, Nat.cast_mul]
  unfold denom scale L m
  norm_num
  ring

theorem J_eq {j d : ℕ} (h : error j d = 0) (i : ℕ) (hi : i < 511) :
    J (T j) (m * (Y j i - Y j (i+1))) =
      term j d i / (2 * (P j : ℚ) * denom) := by
  rw [T_eq, mul_sub, Y_eq h i (by omega), Y_eq h (i+1) (by omega), ← sub_div]
  have hd : 0 < denom := by norm_num [denom, scale, L]
  rw [hinge _ _ _ _ (P_pos j) hd]
  simp only [term, sq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, pow_two]

theorem J_sum {j d : ℕ} (h : error j d = 0) :
    (∑ i ∈ range 511, J (T j) (m * (Y j i - Y j (i+1)))) =
      total j d / (2 * (P j : ℚ) * denom) := by
  rw [total_sum, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i hi => (J_eq h i (mem_range.mp hi)).trans (div_eq_mul_inv _ _)

theorem cleared {l r q z u : ℚ} (hl : 0 < l) (hr : 0 < r) (hq : 0 < q)
    (h : (12699 * (q*l) + 100000 * z) * r ≤ 100000 * u * q) :
    1 + z / (q*l) - u / (l*r) ≤ 87301/100000 := by
  have he : 1 + z / (q*l) - u / (l*r) = ((q*l+z)*r-u*q)/(q*l*r) := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (mul_pos (mul_pos hq hl) hr) (by norm_num)]
  linarith only [h]

theorem combine (t p z s m l r : ℚ) (hp : 0 < p) (hs : 0 < s)
    (hm : 0 < m) (hl : 0 < l) :
    1 + t / l / (2*m) + z / (2*p*(2*s*l)) / m - 61 * (t/l) * m / r =
    1 + (t*(2*p*s) + z) / (2*m*(2*p*s)*l) - t*61*m / (l*r) := by
  congr 1
  · field_simp
    ring
  · simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem cost_eq {j d : ℕ} (h : error j d = 0) :
    cost j = 1 + ((t j : ℚ) * U j + total j d) / (Q j * (L : ℚ)) -
      ((t j : ℚ)*61*m) / (L * (R j : ℚ)) := by
  rw [cost, J_sum h]
  unfold T Q U R denom
  push_cast
  exact combine _ _ _ _ _ _ _ (Nat.cast_pos.mpr (P_pos j))
    (Nat.cast_pos.mpr (by decide : 0 < scale)) (Nat.cast_pos.mpr (by decide : 0 < m))
    (Nat.cast_pos.mpr (by decide : 0 < L))

/-- Exact upper bound on the rational envelope, including the endpoint row. -/
theorem grid_bound (j : ℕ) (hj : j < 512) : cost j ≤ 87301 / 100000 := by
  obtain ⟨d, hd⟩ := checked_rows j hj
  rw [checkRow, Nat.add_eq, Nat.add_eq_zero_iff, excess, Nat.sub_eq_zero_iff_le] at hd
  rw [cost_eq hd.1]
  have hq : 0 < Q j := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.mul_pos (by decide) (P_pos j)) (by decide))
  have hr : 0 < R j := Nat.mul_pos (by decide) (Nat.succ_pos _)
  apply cleared (Nat.cast_pos.mpr (by decide : 0 < L)) (Nat.cast_pos.mpr hr)
    (Nat.cast_pos.mpr hq)
  exact_mod_cast hd.2

end EffectiveMackeyGleason.MirrorGrid
