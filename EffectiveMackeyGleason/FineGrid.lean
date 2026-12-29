import EffectiveMackeyGleason.FineCells
import EffectiveMackeyGleason.MirrorGrid

/-!
Exact rational mirror envelope on the 1024 by 1024 mesh.

The definitions of the ordinate and cost do not use witness data.
The reflection proof identifies the checked integers with the least
upper cube roots and with the three branches of the integrated hinge.
-/

namespace EffectiveMackeyGleason.FineGrid

open Finset

open EffectiveMackeyGleason.MirrorGrid (cubeUp cubeUp_cube block block_sum err_root J hinge)

def T (j : ℕ) : ℚ := (t j : ℚ) / L

def Y (j i : ℕ) : ℚ :=
  ((cubeUp (a j i) : ℚ) + cubeUp (b j i)) / (2 * scale)

/-- The summand at index i uses the edge from i to i+1. -/
def cost (j : ℕ) : ℚ :=
  1 + T j / (2*m) +
    (∑ i ∈ range 1023, J (T j) (m * (Y j i - Y j (i+1)))) / m -
    127 * T j * m / (256 * (m + (j : ℚ) + 1))

/-- Clearing the two factors and scaling each ordinate by m^4 gives the
integer radicands below. -/
theorem Y_formula (j i : ℕ) :
    Y j i =
      ((cubeUp (((m+i)*(m^2-j*i)*m^3)^2) : ℚ) +
        cubeUp (((m-i)*(m^2+(j+1)*i)*m^3)^2)) / (2 * (↑(m^4 : ℕ) : ℚ)) := by
  simp only [Y, a, b, MirrorGrid.sq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, pow_two]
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
    max u v / 102400 = max (u/102400) (v/102400) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right ((div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 102400)).mpr h)]
  · rw [max_eq_left h, max_eq_left ((div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 102400)).mpr h)]

/-- The natural subtraction in the integer slope only truncates a branch
that is already dominated by the constant candidate. -/
theorem T_formula (j : ℕ) :
    T j = max (1.4 - 2.8 * (j : ℚ) / 1024)
      (max 0.84 (0.57 + 0.54 * (j : ℚ) / 1024)) := by
  unfold T t L
  simp only [Nat.cast_max, Nat.cast_ofNat, max_scale]
  have he : max (86016 / (102400 : ℚ)) (↑(58368 + 54*j : ℕ) / (102400 : ℚ)) =
      max 0.84 (0.57 + 0.54 * (j : ℚ) / 1024) := by
    congr 1
    · norm_num
    · push_cast
      ring
  rw [he]
  by_cases hj : 280*j ≤ 143360
  · rw [Nat.cast_sub hj]
    push_cast
    congr 1
    ring
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hj), Nat.cast_zero, zero_div,
      max_eq_right (le_trans (by norm_num : (0:ℚ) ≤ 0.84) (le_max_left _ _))]
    have hq : (143360 : ℚ) < 280 * (j : ℚ) := by exact_mod_cast Nat.lt_of_not_ge hj
    exact (max_eq_right (le_trans (by linarith : 1.4 - 2.8 * (j : ℚ) / 1024 ≤ 0.84)
      (le_max_left _ _))).symm

theorem block_all (f : ℕ → ℕ) :
    block f 10 0 = ∑ i ∈ range 1024, f i := by
  simpa using block_sum f 10 0

theorem read_height {j d : ℕ} (h : error j d = 0) (i : ℕ) (hi : i < 1024) :
    Y j i = (y d i : ℚ) / (2 * scale) := by
  rw [error, block_all, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  have he := h i (mem_range.mpr hi)
  rw [Nat.add_eq, Nat.add_eq_zero_iff] at he
  rw [Y, y, Nat.add_eq, Nat.cast_add, err_root he.1, err_root he.2]

theorem total_sum (j d : ℕ) :
    total j d = ∑ i ∈ range 1023, term j d i := by
  rw [total, Nat.sub_eq, block_all, show 1024 = 1023+1 by rfl, sum_range_succ,
    Nat.add_sub_cancel]

theorem t_pos (j : ℕ) : 0 < t j :=
  lt_of_lt_of_le (by decide : 0 < 86016) ((le_max_left _ _).trans (le_max_right _ _))

theorem T_pos (j : ℕ) : 0 < T j := by
  exact div_pos (Nat.cast_pos.mpr (t_pos j)) (Nat.cast_pos.mpr (by decide : 0 < L))

theorem P_pos (j : ℕ) : 0 < P j :=
  Nat.mul_pos (by decide) (t_pos j)

private def denom : ℚ := 2 * scale * L

theorem T_eq (j : ℕ) : T j = P j / denom := by
  unfold T P denom scale L
  rw [Nat.mul_eq, Nat.cast_mul]
  norm_num
  ring

theorem Y_eq {j d : ℕ} (h : error j d = 0) (i : ℕ) (hi : i < 1024) :
    (m : ℚ) * Y j i = v d i / denom := by
  rw [read_height h i hi, v, Nat.mul_eq, Nat.cast_mul]
  unfold denom scale L m
  norm_num
  ring

theorem J_eq {j d : ℕ} (h : error j d = 0) (i : ℕ) (hi : i < 1023) :
    J (T j) (m * (Y j i - Y j (i+1))) =
      term j d i / (2 * (P j : ℚ) * denom) := by
  rw [T_eq, mul_sub, Y_eq h i (by omega), Y_eq h (i+1) (by omega), ← sub_div]
  have hd : 0 < denom := by norm_num [denom, scale, L]
  rw [hinge _ _ _ _ (P_pos j) hd]
  simp only [term, MirrorGrid.sq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, pow_two]

theorem J_sum {j d : ℕ} (h : error j d = 0) :
    (∑ i ∈ range 1023, J (T j) (m * (Y j i - Y j (i+1)))) =
      total j d / (2 * (P j : ℚ) * denom) := by
  rw [total_sum, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i hi => (J_eq h i (mem_range.mp hi)).trans (div_eq_mul_inv _ _)

theorem cleared {g l r q z u : ℚ} (hl : 0 < l) (hr : 0 < r) (hq : 0 < q)
    (h : (g * (q*l) + 1000000 * z) * r < 1000000 * u * q) :
    1 + z / (q*l) - u / (l*r) < (1000000-g)/1000000 := by
  have he : 1 + z / (q*l) - u / (l*r) = ((q*l+z)*r-u*q)/(q*l*r) := by
    field_simp
    ring
  rw [he, div_lt_div_iff₀ (mul_pos (mul_pos hq hl) hr) (by norm_num)]
  linarith only [h]

theorem combine (t p z s m l r : ℚ) (hp : 0 < p) (hs : 0 < s)
    (hm : 0 < m) (hl : 0 < l) :
    1 + t / l / (2*m) + z / (2*p*(2*s*l)) / m - 127 * (t/l) * m / r =
    1 + (t*(2*p*s) + z) / (2*m*(2*p*s)*l) - t*127*m / (l*r) := by
  congr 1
  · field_simp
    ring
  · simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem cost_eq {j d : ℕ} (h : error j d = 0) :
    cost j = 1 + ((t j : ℚ) * U j + total j d) / (Q j * (L : ℚ)) -
      ((t j : ℚ)*127*m) / (L * (R j : ℚ)) := by
  rw [cost, J_sum h]
  unfold T Q U R denom
  push_cast
  exact combine _ _ _ _ _ _ _ (Nat.cast_pos.mpr (P_pos j))
    (Nat.cast_pos.mpr (by decide : 0 < scale)) (Nat.cast_pos.mpr (by decide : 0 < m))
    (Nat.cast_pos.mpr (by decide : 0 < L))

theorem grid_gap (j : ℕ) (hj : j < 1024) :
    cost j < (1000000 - (gap j : ℚ)) / 1000000 := by
  obtain ⟨d, hd⟩ := checked_rows j hj
  rw [checkRow, Nat.add_eq, Nat.add_eq_zero_iff, excess, Nat.sub_eq_zero_iff_le] at hd
  rw [cost_eq hd.1]
  have hq : 0 < Q j := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.mul_pos (by decide) (P_pos j)) (by decide))
  have hr : 0 < R j := Nat.mul_pos (by decide) (Nat.succ_pos _)
  apply cleared (Nat.cast_pos.mpr (by decide : 0 < L)) (Nat.cast_pos.mpr hr)
    (Nat.cast_pos.mpr hq)
  exact_mod_cast (show _ < _ from Nat.lt_of_succ_le hd.2)

/-- The peak is strictly between consecutive millionths. -/
theorem peak_lower : 870014 / 1000000 < cost 512 := by
  have cert : ∃ d, error 512 d = 0 ∧
      1000000 * (t 512 * 127 * m) * Q 512 <
        (129986 * (Q 512 * L) + 1000000 * (t 512 * U 512 + total 512 d)) * R 512 :=
    ⟨fineDigits 512, by decide +kernel⟩
  obtain ⟨d, hd, hb⟩ := cert
  rw [cost_eq hd]
  suffices ∀ l r q z u : ℚ, 0 < l → 0 < r → 0 < q →
      1000000 * u * q < (129986 * (q*l) + 1000000 * z) * r →
      870014/1000000 < 1 + z / (q*l) - u / (l*r) by
    apply this _ _ _ _ _ (Nat.cast_pos.mpr (by decide : 0 < L))
      (Nat.cast_pos.mpr (by decide : 0 < R 512)) (Nat.cast_pos.mpr (by decide : 0 < Q 512))
    exact_mod_cast hb
  intro l r q z u hl hr hq h
  have he : 1 + z / (q*l) - u / (l*r) = ((q*l+z)*r-u*q)/(q*l*r) := by
    field_simp
    ring
  rw [he, div_lt_div_iff₀ (by norm_num) (mul_pos (mul_pos hq hl) hr)]
  linarith only [h]

theorem off_peak (j : ℕ) (hj : j < 1024) (hne : j ≠ 512) :
    cost j < 870014 / 1000000 := by
  have h := grid_gap j hj
  norm_num [gap, hne] at h ⊢
  exact h

theorem unique_peak (j : ℕ) (hj : j < 1024) (hne : j ≠ 512) :
    cost j < cost 512 :=
  (off_peak j hj hne).trans peak_lower

theorem grid_bound_strict (j : ℕ) (hj : j < 1024) : cost j < 870015 / 1000000 := by
  by_cases h : j = 512
  · subst j
    have h := grid_gap 512 (by decide)
    norm_num [gap] at h ⊢
    exact h
  exact (off_peak j hj h).trans (by norm_num)

theorem grid_bound (j : ℕ) (hj : j < 1024) : cost j ≤ 870015 / 1000000 :=
  (grid_bound_strict j hj).le

end EffectiveMackeyGleason.FineGrid
