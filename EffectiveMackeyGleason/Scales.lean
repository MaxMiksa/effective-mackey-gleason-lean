import EffectiveMackeyGleason.Constants

noncomputable section
namespace EMG
open Constants

def depth : ℕ := 2^40
def grid : ℕ := 2^256
def bits : ℕ := 259 * (depth + 2)
def width : ℕ := 2^bits
def sliceLimit (m : ℕ) : ℕ := (2*m)^(10*m^3)
def slices : ℕ := sliceLimit width
def bw (G : ℝ) := 2^60 * (slices : ℝ) * (width : ℝ)^5 * c G
def effective (G : ℝ) := kappa * bw G
def infiniteEffective (G : ℝ) := kappa * 2^30 * c G

theorem bits_eq : bits = 284773511594502 := by norm_num [bits, depth]
theorem bits_lt : bits < 2^49 := by rw [bits_eq]; norm_num
theorem width_eq : width = (8*grid)^(depth+2) := by
  unfold width bits
  rw [pow_mul]
  have a : (2:ℕ)^259 = 8*grid := by norm_num [grid]
  rw [a]

theorem width_pos : 1 ≤ width := Nat.one_le_pow _ _ (by decide)
theorem limit_pos {m : ℕ} (h : 1 ≤ m) : 1 ≤ sliceLimit m :=
  Nat.one_le_pow _ _ (Nat.mul_pos (by decide) h)
theorem slices_pos : 1 ≤ slices := limit_pos width_pos
theorem width_real : 1 ≤ (width : ℝ) := by exact_mod_cast width_pos
theorem slices_real : 1 ≤ (slices : ℝ) := by exact_mod_cast slices_pos

theorem slice_count {n m : ℕ} (hn : n ≤ m) (hm : 1 ≤ m) :
    2^n * 2^(m^2) * (m+1)^(m+m^2) ≤ sliceLimit m := by
  unfold sliceLimit
  have h : 2 ≤ 2*m := by omega
  have ha : m ≤ m^2 := by nlinarith
  have hb : m^2 ≤ m^3 := by nlinarith [Nat.mul_le_mul_left m ha]
  calc
    _ ≤ (2*m)^n * (2*m)^(m^2) * (2*m)^(m+m^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left h _))
        (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem width_large : depth + 256 ≤ bits := by unfold bits; omega

theorem leaf_ratio : (2:ℝ)^depth / width ≤ 1/2^256 := by
  have hw : 0 < (width : ℝ) := lt_of_lt_of_le zero_lt_one width_real
  rw [div_le_div_iff₀ hw (by positivity), one_mul, ← pow_add]
  unfold width
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) width_large

theorem slices_count :
    2^depth * 2^(width^2) * (width+1)^(width+width^2) ≤ slices := by
  have h : depth ≤ width := (show depth ≤ bits by have := width_large; omega).trans
    (Nat.lt_two_pow_self (n := bits)).le
  exact slice_count h width_pos

theorem bw_pos {G : ℝ} (h : 0 ≤ G) : 0 < bw G := by
  have a : 0 < (width : ℝ) := lt_of_lt_of_le zero_lt_one width_real
  have b : 0 < (slices : ℝ) := lt_of_lt_of_le zero_lt_one slices_real
  have d := c_pos h
  exact mul_pos (mul_pos (mul_pos (by norm_num) b) (pow_pos a 5)) d

theorem effective_factor (G : ℝ) :
    effective G = kappa * 2^60 * c G * (slices : ℝ) * (width : ℝ)^5 := by
  unfold effective bw
  ring

theorem effective_cap {G r : ℝ} (h : kappa * 2^60 * c G < r) :
    effective G < r * (slices : ℝ) * (width : ℝ)^5 := by
  rw [effective_factor]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right h (lt_of_lt_of_le zero_lt_one slices_real))
    (pow_pos (lt_of_lt_of_le zero_lt_one width_real) _)

theorem unrestricted_cap : effective G₁ < 1.344*10^56 * (slices : ℝ) * (width : ℝ)^5 :=
  effective_cap prefix_G₁_lt

theorem borel_cap : effective G₀ < 1.594*10^45 * (slices : ℝ) * (width : ℝ)^5 :=
  effective_cap prefix_G₀_lt

theorem exponent_bound {b : ℕ} (hle : 187 + 5*b ≤ 2^(3*b))
    (h : 10*(b+1)+1 ≤ 2^52) :
    187 + (b+1)*(10*(2^b)^3) + b*5 ≤ 2^(3*b+52) := by
  rw [pow_add, ← pow_mul, mul_comm b 3]
  nlinarith only [hle, Nat.mul_le_mul_right (2^(3*b)) h]

theorem exponential_compare {b : ℕ} (lo : 187 + 5*b ≤ 2^(3*b))
    (hi : 10*(b+1)+1 ≤ 2^52) :
    (2:ℝ)^187 * (sliceLimit (2^b) : ℝ) * ((↑((2:ℕ)^b)) : ℝ)^5 ≤
      (2:ℝ)^(2^(3*b+52) : ℕ) := by
  have j : (sliceLimit (2^b) : ℝ) = ((2:ℝ)^(b+1))^(10*((2:ℕ)^b)^3) := by
    unfold sliceLimit
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
      pow_succ (2:ℝ) b, mul_comm (2:ℝ)]
  rw [j, ← pow_mul, ← pow_add, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) b 5, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (exponent_bound lo hi)

theorem huge_cap {G : ℝ} (h : kappa * 2^60 * c G < 2^187) :
    effective G < (2:ℝ)^(2^854320534783558 : ℕ) := by
  apply lt_of_lt_of_le (effective_cap h)
  have lo : 187 + 5*bits ≤ 2^(3*bits) := by
    apply le_trans (b := (2:ℕ)^52)
    · rw [bits_eq]; norm_num
    · apply Nat.pow_le_pow_right (by decide)
      rw [bits_eq]; norm_num
  have hi : 10*(bits+1)+1 ≤ 2^52 := by rw [bits_eq]; norm_num
  have eq : 3*bits+52 = 854320534783558 := by rw [bits_eq]
  rw [← eq]
  exact exponential_compare lo hi

end EMG
