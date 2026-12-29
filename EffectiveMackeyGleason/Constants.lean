import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scalar estimates for the explicit Mackey–Gleason constants. -/
noncomputable section

namespace EMG.Constants

def K : ℝ := 89 / 2
def A₃ : ℝ := 17230000000
def G₀ : ℝ := 12.897
def G₁ : ℝ := 2735503720012.897
def Cnorm : ℝ := 2403
def a₀ : ℝ := 4814
def δ₀ : ℝ := 1 / Real.sqrt 2
def Cprod (G : ℝ) : ℝ := 16 * G + 7 * K
def e₀ (G : ℝ) : ℝ := 6 * (1 + 8 * Real.sqrt 2)^4 * (Cprod G + 1)
def k₀ (G : ℝ) : ℝ :=
  16 * G + 6 * K + 7 + (16 * G + 2 * Cnorm) * δ₀
def boot (G : ℝ) : ℝ := 10^5 * a₀^4 * e₀ G / 256
def D (G : ℝ) : ℝ := 5 + 2 * boot G
def c (G : ℝ) : ℝ := 1 + K + D G + boot G
def kappa : ℝ := 20 / (1 - Real.sqrt 31 / 16)

theorem G₀_pos : 0 < G₀ := by norm_num [G₀]
theorem G₁_pos : 0 < G₁ := by norm_num [G₁]
theorem G₁_eq : G₁ = 4 * A₃ * (1 + 3 * G₀) + G₀ := by norm_num [G₁, A₃, G₀]
theorem Cnorm_eq : Cnorm = 54 * K := by norm_num [Cnorm, K]
theorem a₀_eq : a₀ = 8 + 2 * Cnorm := by norm_num [a₀, Cnorm]
theorem c_eq (G : ℝ) : c G = 50.5 + 3 * boot G := by unfold c D K; ring

theorem e₀_pos {G : ℝ} (h : 0 ≤ G) : 0 < e₀ G := by
  unfold e₀ Cprod K
  positivity

theorem boot_pos {G : ℝ} (h : 0 ≤ G) : 0 < boot G := by
  have := e₀_pos h
  unfold boot a₀
  positivity

theorem D_pos {G : ℝ} (h : 0 ≤ G) : 0 < D G := by
  unfold D
  linarith [boot_pos h]

theorem c_pos {G : ℝ} (h : 0 ≤ G) : 0 < c G := by
  rw [c_eq]
  linarith [boot_pos h]

theorem sqrt31_bounds : 5.5677643 < Real.sqrt 31 ∧ Real.sqrt 31 < 5.5677644 := by
  rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

theorem kappa_den_pos : 0 < 1 - Real.sqrt 31 / 16 := by linarith [sqrt31_bounds.2]
theorem kappa_pos : 0 < kappa := div_pos (by norm_num) kappa_den_pos

theorem kappa_bounds : 30.67415 < kappa ∧ kappa < 30.675 := by
  unfold kappa
  rw [lt_div_iff₀ kappa_den_pos, div_lt_iff₀ kappa_den_pos]
  constructor <;> linarith [sqrt31_bounds.1, sqrt31_bounds.2]

theorem sqrt2_bounds : 1.4142135 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4142136 := by
  rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

theorem δ₀_bounds : 1 / 2 < δ₀ ∧ δ₀ < 1 := by
  unfold δ₀
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith [sqrt2_bounds.1, sqrt2_bounds.2]

theorem k₀_lt_e₀ {G : ℝ} (h : 0 ≤ G) : k₀ G < e₀ G := by
  have hu := mul_le_mul_of_nonneg_left δ₀_bounds.2.le
    (show 0 ≤ 16 * G + 2 * Cnorm by unfold Cnorm; positivity)
  have hl : 6 * (1 + 8 * 1)^4 * (Cprod G + 1) ≤ e₀ G := by
    unfold e₀ Cprod K
    gcongr
    linarith [sqrt2_bounds.1]
  unfold Cprod K at hl
  unfold k₀ K Cnorm
  unfold Cnorm at hu
  linarith

theorem net_den_gt_one : 1 < a₀ * δ₀^5 := by
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) δ₀_bounds.1.le 5
  unfold a₀
  linarith

theorem fixed_fee_lt_boot {G : ℝ} (h : 0 ≤ G) :
    32 * a₀^4 * e₀ G + 2 * k₀ G < boot G := by
  unfold boot a₀
  linarith [e₀_pos h, k₀_lt_e₀ h]

theorem boot_arms {G : ℝ} (h : 0 ≤ G) :
    2 * k₀ G < boot G ∧ 8 * e₀ G / (a₀ * δ₀^5) < boot G := by
  have he := e₀_pos h
  have hb : 8 * e₀ G < boot G := by unfold boot a₀; linarith
  refine ⟨by linarith [k₀_lt_e₀ h], ?_⟩
  exact lt_of_le_of_lt (div_le_self (by positivity) net_den_gt_one.le) hb

theorem boot_max {G : ℝ} (h : 0 ≤ G) :
    max (max (2 * k₀ G) (8 * e₀ G / (a₀ * δ₀^5)))
      (10^5 * a₀^4 * e₀ G / 256) = boot G :=
  max_eq_right (max_le (boot_arms h).1.le (boot_arms h).2.le)

def fixedNet : ℝ := 1 / (2 * a₀)

theorem fixedNet_range : 0 < fixedNet ∧ fixedNet < δ₀ := by
  unfold fixedNet a₀
  exact ⟨by norm_num, lt_trans (by norm_num) δ₀_bounds.1⟩

theorem fixedNet_absorb {G d ε : ℝ} (h : 0 ≤ G) (hε : 0 ≤ ε)
    (hd : d ≤ a₀ * d * fixedNet + e₀ G * ε / fixedNet^4 + k₀ G * ε) :
    d ≤ boot G * ε := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (fixed_fee_lt_boot h).le hε)
  unfold fixedNet a₀ at *
  ring_nf at hd ⊢
  linarith

def KA (G : ℝ) : ℝ :=
  5 * (4:ℝ)^((-4:ℝ)/5) * a₀^((4:ℝ)/5) * (e₀ G)^((1:ℝ)/5)

def KB (G : ℝ) : ℝ := max (k₀ G) (4 * e₀ G / (a₀ * δ₀^5))

theorem KA_pow {G : ℝ} (h : 0 ≤ G) : (2 * KA G)^5 = boot G := by
  have ha : 0 ≤ a₀ := by norm_num [a₀]
  unfold KA boot
  simp only [mul_pow, ← Real.rpow_mul_natCast (e₀_pos h).le,
    ← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
  rw [show (-4:ℝ)/5 * ↑(5:ℕ) = -(↑(4:ℕ):ℝ) by norm_num,
      show (4:ℝ)/5 * ↑(5:ℕ) = ↑(4:ℕ) by norm_num,
      show (1:ℝ)/5 * ↑(5:ℕ) = 1 by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
  ring

theorem boot_max_K {G : ℝ} (h : 0 ≤ G) :
    max (2 * KB G) ((2 * KA G)^5) = boot G := by
  rw [KA_pow h, KB, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply max_eq_right
  apply max_le (boot_arms h).1.le
  convert (boot_arms h).2.le using 1
  ring

/-! The column with the common factor J m⁵ removed, and the properly infinite column. -/

theorem boot_upper {G : ℝ} (h : 0 ≤ G) :
    boot G ≤ 10^5 * a₀^4 * (6 * (1 + 8 * 1.4142136)^4 * (Cprod G + 1)) / 256 := by
  unfold boot e₀ a₀ Cprod K
  gcongr
  exact sqrt2_bounds.2.le

theorem boot_G₀_tight : boot G₀ < 1.50154 * 10^25 := by
  apply lt_of_le_of_lt (boot_upper G₀_pos.le)
  norm_num [a₀, Cprod, K, G₀]

theorem boot_G₁_tight : boot G₁ < 1.26663 * 10^36 := by
  apply lt_of_le_of_lt (boot_upper G₁_pos.le)
  norm_num [a₀, Cprod, K, G₁]

theorem boot_G₀_lt : boot G₀ < 1.502 * 10^25 :=
  lt_trans boot_G₀_tight (by norm_num)

theorem boot_G₁_lt : boot G₁ < 1.267 * 10^36 :=
  lt_trans boot_G₁_tight (by norm_num)

theorem prefix_upper {G U : ℝ} (h : 0 ≤ G) (hb : boot G < U) (n : ℕ) :
    kappa * 2^n * c G < 30.675 * 2^n * (50.5 + 3 * U) := by
  have hc := c_pos h
  have hu : c G < 50.5 + 3 * U := by rw [c_eq]; linarith
  exact mul_lt_mul (mul_lt_mul_of_pos_right kappa_bounds.2 (by positivity)) hu.le
    hc (by positivity)

theorem prefix_G₀_lt : kappa * 2^60 * c G₀ < 1.594 * 10^45 :=
  lt_trans (prefix_upper G₀_pos.le boot_G₀_tight 60) (by norm_num)

theorem prefix_G₁_lt : kappa * 2^60 * c G₁ < 1.344 * 10^56 :=
  lt_trans (prefix_upper G₁_pos.le boot_G₁_tight 60) (by norm_num)

theorem infinite_G₀_lt : kappa * 2^30 * c G₀ < 1.484 * 10^36 :=
  lt_trans (prefix_upper G₀_pos.le boot_G₀_tight 30) (by norm_num)

theorem infinite_G₁_lt : kappa * 2^30 * c G₁ < 1.252 * 10^47 :=
  lt_trans (prefix_upper G₁_pos.le boot_G₁_tight 30) (by norm_num)

theorem prefix_G₀_bits : kappa * 2^60 * c G₀ < 2^187 :=
  lt_trans prefix_G₀_lt (by norm_num)

theorem prefix_G₁_bits : kappa * 2^60 * c G₁ < 2^187 :=
  lt_trans prefix_G₁_lt (by norm_num)

/-! §II.3. Scalar inequalities for the Boolean cut, coordinates and net. -/

theorem boolean_cut {n l r boundary : ℝ} (hn : 0 < n)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hl' : l ≤ n) (hr' : r ≤ n)
    (hb : (7 - 2 * Real.sqrt 6) * (l+r) * (1 - (l+r)/(2*n)) ≤ boundary) :
    min l (n-r) ≤ (boundary + l - r)/2 := by
  have hs : 2 ≤ 7 - 2 * Real.sqrt 6 := by
    have : Real.sqrt 6 < 5/2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have he : 2 * (l+r) * (1 - (l+r)/(2*n)) ≤ boundary := by
    refine le_trans ?_ hb
    have ht : 0 ≤ 1 - (l+r)/(2*n) := sub_nonneg.mpr
      ((div_le_one (by positivity)).2 (by linarith))
    gcongr
  field_simp at he
  rw [div_le_iff₀ (by positivity)] at he
  have hc : 0 ≤ (l+r) * (2*n-l-r) - n * min (l+r) (2*n-l-r) := by
    rcases le_total (l+r) (2*n-l-r) with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (show 0 ≤ l+r by linarith) (show 0 ≤ n-l-r by linarith)]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (show 0 ≤ 2*n-l-r by linarith) (show 0 ≤ l+r-n by linarith)]
  have hd : min (l+r) (2*n-l-r) ≤ boundary := by
    apply le_of_mul_le_mul_left _ hn
    linarith
  rcases min_le_iff.mp hd with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem boolean_fees {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    7 * (p+q) + 34 * max p q ≤ 41 * (p+q) ∧ 41 * (p+q) ≤ K * (p+q) := by
  have : max p q ≤ p+q := max_le (by linarith) (by linarith)
  unfold K
  constructor <;> linarith

theorem coordinate_sum : 12 + 3 * (1 + 2 * Real.sqrt 2) < 27 := by
  linarith [sqrt2_bounds.2]

theorem coordinate_norm {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    (12 + 3 * (1 + 2 * Real.sqrt 2)) * (2 * (B + K * ε)) ≤ Cnorm * (B + ε) := by
  unfold K Cnorm
  apply le_trans (mul_le_mul_of_nonneg_right coordinate_sum.le (by positivity))
  linarith

theorem rank_one_sum {x y z : ℝ} (h : x^2 + y^2 + z^2 = 1) :
    1 + 4 * Real.sqrt 2 * (x*y + x*z + y*z) < 7 := by
  have hs : x*y + x*z + y*z ≤ 1 := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]
  have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * Real.sqrt 2)
  linarith [sqrt2_bounds.2]

theorem product_fee {G ε s : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε) (hs : s ≤ 7) :
    2 * G * ε + s * (2 * G * ε + K * ε) ≤ Cprod G * ε := by
  unfold Cprod K
  have := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2*G*ε + 89/2*ε)
  linarith

theorem product_block {G ε μ : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (w q ν : Fin 9 → ℝ) (hw : ∑ i, |w i| ≤ 7)
    (hμ : |μ - ∑ i, w i * q i| ≤ 2*G*ε)
    (hq : ∀ i, |q i - ν i| ≤ 2*G*ε + K*ε) :
    |μ - ∑ i, w i * ν i| ≤ Cprod G * ε := by
  have ht : |(∑ i, w i * q i) - ∑ i, w i * ν i| ≤
      (∑ i, |w i|) * (2*G*ε + K*ε) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)
  exact (abs_sub_le μ _ _).trans ((add_le_add hμ ht).trans (product_fee hG hε hw))

theorem two_ray_fee {B G ε η x y z a b u v : ℝ}
    (hx : |x-a| ≤ 2*G*ε) (hz : |z-b| ≤ 2*G*ε)
    (hz' : |z-u| ≤ 2*G*ε) (hy : |y-v| ≤ 2*G*ε)
    (hab : |a-b| ≤ (B+2*G*ε)*(2*η)) (huv : |u-v| ≤ (B+2*G*ε)*(2*η)) :
    |x-y| ≤ 4*(B+2*G*ε)*η + 8*G*ε := by
  rw [abs_le] at *
  constructor <;> linarith

def gridCount (δ : ℝ) : ℕ := ⌈8 * Real.sqrt 2 / δ⌉₊

theorem grid_width {δ : ℝ} (hδ : 0 < δ) :
    0 < (gridCount δ : ℝ) ∧ 2 / (gridCount δ : ℝ) ≤ δ / (4 * Real.sqrt 2) := by
  have hc : 8 * Real.sqrt 2 / δ ≤ (gridCount δ : ℝ) := Nat.le_ceil _
  have hp : 0 < (gridCount δ : ℝ) := lt_of_lt_of_le (by positivity) hc
  refine ⟨hp, (div_le_div_iff₀ hp (by positivity)).2 ?_⟩
  linarith [(div_le_iff₀ hδ).mp hc]

theorem grid_card {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ δ₀) :
    ((3 * gridCount δ ^ 4 : ℕ) : ℝ) ≤ 3 * (1 + 8 * Real.sqrt 2)^4 / δ^4 := by
  have hc : (gridCount δ : ℝ) < 8 * Real.sqrt 2 / δ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ht : (gridCount δ : ℝ) ≤ (1 + 8 * Real.sqrt 2) / δ := by
    rw [le_div_iff₀ hδ]
    have := (lt_div_iff₀ hδ).mp (show (gridCount δ : ℝ) - 1 < 8 * Real.sqrt 2 / δ
      by linarith)
    linarith [δ₀_bounds.2]
  push_cast
  rw [mul_div_assoc, ← div_pow]
  gcongr

theorem grid_strict {δ r : ℝ} (hδ : 0 < δ)
    (hr : r ≤ 2 * (2 * (2 / (gridCount δ : ℝ)))) : r < δ := by
  have ht : δ / (4 * Real.sqrt 2) < δ/4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_lt_mul_of_pos_left sqrt2_bounds.1 hδ]
  linarith [(grid_width hδ).2]

def E₁ (G B ε δ l : ℝ) : ℝ :=
  4 * (B + 2*G*ε) * δ + 8*G*ε + l*(Cprod G+1)*ε + Cnorm*(B+ε)*δ

theorem net_fee {G B ε δ l : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hδ : δ ≤ δ₀) (hl : l ≤ 3 * (1 + 8 * Real.sqrt 2)^4 / δ^4) :
    2 * E₁ G B ε δ l + (7 + 6*K)*ε ≤ a₀*B*δ + e₀ G*ε/δ^4 + k₀ G*ε := by
  have ht := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (Cprod G + 1)*ε by unfold Cprod K; positivity)
  have hu := mul_le_mul_of_nonneg_left hδ
    (show 0 ≤ (16*G + 2*Cnorm)*ε by unfold Cnorm; positivity)
  unfold E₁ e₀ k₀
  rw [a₀_eq]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith

theorem fixedNet_boot {G d ε l : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hl : l ≤ 3 * (1 + 8 * Real.sqrt 2)^4 / fixedNet^4)
    (hd : d ≤ 2 * E₁ G d ε fixedNet l + (7 + 6*K)*ε) :
    d ≤ boot G * ε :=
  fixedNet_absorb hG hε (hd.trans (net_fee hG hε fixedNet_range.2.le hl))

theorem rank_fee {d E ε : ℝ}
    (hd : d ≤ E + (E + (2+3*K)*ε + ε) + (2+3*K)*ε + 2*ε) :
    d ≤ 2*E + (7+6*K)*ε := by linarith

theorem fixed_grid_boot {G d ε : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hd : d ≤ 2 * E₁ G d ε fixedNet (↑(3 * gridCount fixedNet ^ 4 : ℕ)) + (7 + 6*K)*ε) :
    d ≤ boot G * ε :=
  fixedNet_boot hG hε (grid_card fixedNet_range.1 fixedNet_range.2.le) hd

/-! §II.1. Double the latitude modulo one. The excess over 2R(1+t)
at least doubles at every step, yet is bounded above. -/

def radialError (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - ((1-t)*f 0 + t*f 1)

theorem radial_add {f : ℝ → ℝ} {R : ℝ}
    (hf : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
      |f a + f b + f c| ≤ R)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    |radialError f a + radialError f b - radialError f (a+b)| ≤ 2*R := by
  have h := abs_le.mp (hf a b (1-(a+b)) ha hb (by linarith) (by ring))
  have k := abs_le.mp (hf (a+b) 0 (1-(a+b)) (by linarith) le_rfl (by linarith) (by ring))
  unfold radialError
  rw [abs_le]
  constructor <;> linarith

theorem radial_step {f : ℝ → ℝ} {R : ℝ}
    (hf : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
      |f a + f b + f c| ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, 2*(|radialError f t| - 2*R*(1+t)) ≤
      |radialError f u| - 2*R*(1+u) := by
  obtain ⟨ht, ht'⟩ := ht
  by_cases h : t+t ≤ 1
  · refine ⟨t+t, ⟨by linarith, h⟩, ?_⟩
    have k := abs_le.mp (radial_add hf ht ht h)
    rcases le_total 0 (radialError f t) with hp | hp
    · rw [abs_of_nonneg hp]
      linarith [le_abs_self (radialError f (t+t))]
    · rw [abs_of_nonpos hp]
      linarith [neg_le_abs (radialError f (t+t))]
  · refine ⟨2*t-1, ⟨by linarith, by linarith⟩, ?_⟩
    have k := radial_add hf ht (show 0 ≤ 1-t by linarith) (by linarith)
    have j := radial_add hf (show 0 ≤ 1-t by linarith) (show 0 ≤ 2*t-1 by linarith)
      (by linarith)
    rw [show t+(1-t) = 1 by ring, show radialError f 1 = 0 by simp [radialError],
      abs_le] at k
    rw [show 1-t+(2*t-1) = t by ring, abs_le] at j
    rcases le_total 0 (radialError f t) with hp | hp
    · rw [abs_of_nonneg hp]
      linarith [le_abs_self (radialError f (2*t-1))]
    · rw [abs_of_nonpos hp]
      linarith [neg_le_abs (radialError f (2*t-1))]

theorem radial_affine {f : ℝ → ℝ} {R B : ℝ} (hR : 0 ≤ R)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |f t| ≤ B)
    (hf : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
      |f a + f b + f c| ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |f t - ((1-t)*f 0 + t*f 1)| ≤ 2*R*(1+t) ∧ 2*R*(1+t) ≤ 4*R := by
  let v := fun u => |radialError f u| - 2*R*(1+u)
  let S := v '' Set.Icc (0:ℝ) 1
  have bdd : BddAbove S := by
    refine ⟨2*B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h0 := hb 0 (by simp)
    have h1 := hb 1 (by simp)
    have hc := abs_add_le ((1-u)*f 0) (u*f 1)
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2),
        abs_of_nonneg hu.1] at hc
    unfold v radialError
    linarith [abs_sub (f u) ((1-u)*f 0 + u*f 1), hb u hu,
      mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left h1 hu.1, mul_nonneg hR hu.1]
  have hv : ∀ u ∈ Set.Icc (0:ℝ) 1, v u ≤ sSup S := fun u hu =>
    le_csSup bdd ⟨u, hu, rfl⟩
  have hs : sSup S ≤ sSup S / 2 := by
    apply csSup_le (show S.Nonempty from ⟨v t, t, ht, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, h⟩ := radial_step hf hu
    change 2 * v u ≤ v w at h
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact h.trans (hv w hw)
  have : v t ≤ 0 := by linarith [hv t ht]
  exact ⟨sub_nonpos.mp this, by nlinarith [ht.2]⟩

theorem real_moments :
    (1:ℝ)/3 + (15/2)*(1/5-1/9) = 1 ∧ 1 + (15/2:ℝ)^2*(1/5-1/9) = 6 := by
  norm_num

theorem complex_moments :
    (1:ℝ)/3 + 12*(1/6-1/9) = 1 ∧ 1 + (12:ℝ)^2*(1/6-1/9) = 9 := by
  norm_num

theorem real_borel_cap : 4 * Real.sqrt 6 + 1/3 < 11 := by
  have : Real.sqrt 6 < 5/2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

theorem complex_borel_cap : 4 * Real.sqrt 9 + 1/3 < G₀ := by
  have : Real.sqrt 9 ≤ 3 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  unfold G₀
  linarith

/-! §II.2. The two pole regimes and the scalar bootstrap. -/

theorem pi_upper : Real.pi < 3.2 := by
  have hp := Real.pi_pos
  have h4 := Real.pi_le_four
  have ht : 0 ≤ Real.pi / 16 := by positivity
  have hu : Real.pi / 16 ≤ 1/4 := by linarith
  have hs := Real.sin_bound (show |Real.pi/16| ≤ 1 by rw [abs_of_nonneg ht]; linarith)
  rw [abs_of_nonneg ht, Real.sin_pi_div_sixteen, abs_le] at hs
  have hr : 1.847 ≤ Real.sqrt (2 + Real.sqrt 2) := by
    apply Real.le_sqrt_of_sq_le
    linarith [sqrt2_bounds.1]
  have hn : Real.sqrt (2 - Real.sqrt (2 + Real.sqrt 2)) ≤ 0.392 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    linarith
  linarith [pow_le_pow_left₀ ht hu 3, pow_le_pow_left₀ ht hu 4]

def poleE (γ R : ℝ) : ℝ := (6 * Real.pi^2 / γ + 42) * R

def poleA (M γ R : ℝ) : ℝ := 48*M*γ + 96*Real.pi^2*R/γ + 724*R

theorem latitude_step {x y z Va Vb Vab M E R : ℝ}
    (hx : Va-E ≤ x) (hy : Vb-E ≤ y) (hz : M/2-Vab-2*R ≤ z)
    (h : x+y+z ≤ R) :
    (Va + M/2) + (Vb + M/2) ≤ (Vab + M/2) + 2*E + 3*R := by
  linarith

def latitude (t γ : ℝ) (j : ℕ) : ℝ := j*t + 2*((j:ℝ)-1)*γ

theorem latitude_bounds {t γ : ℝ} (ht : 0 ≤ t) (hu : t ≤ γ)
    {j : ℕ} (hj : 1 ≤ j) (hj' : (j:ℝ)*(3*γ) ≤ 1) :
    0 ≤ latitude t γ j ∧ latitude t γ j ≤ 1 := by
  have hn : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hg := ht.trans hu
  unfold latitude
  constructor
  · exact add_nonneg (by positivity) (mul_nonneg (by linarith) hg)
  · linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem latitude_iterate {ψ : ℝ → ℝ} {t γ F : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ γ)
    (hs : ∀ a b : ℝ, γ ≤ a → γ ≤ b → a+b ≤ 1 →
      ψ (a-γ) + ψ (b-γ) ≤ ψ (a+b) + F)
    (j : ℕ) (hj : 1 ≤ j) (hj' : (j:ℝ)*(3*γ) ≤ 1) :
    j * ψ t ≤ ψ (latitude t γ j) + ((j:ℝ)-1)*F := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      simp [latitude]
    have hj₀ : 1 ≤ j := by omega
    have hj₁ : (j:ℝ)*(3*γ) ≤ 1 := by push_cast at hj'; linarith
    have hl := (latitude_bounds ht hu hj₀ hj₁).1
    have he : latitude t γ j + γ + (t + γ) = latitude t γ (j+1) := by
      unfold latitude
      push_cast
      ring
    have hk := hs (latitude t γ j + γ) (t + γ) (by linarith) (by linarith)
      (he.le.trans (latitude_bounds ht hu hj hj').2)
    rw [add_sub_cancel_right, add_sub_cancel_right, he] at hk
    have hi := ih hj₀ hj₁
    push_cast
    linarith only [hi, hk]

theorem low_latitude {V : ℝ → ℝ} {M γ R t : ℝ}
    (hM : 0 ≤ M) (hg : 0 < γ) (hg' : γ ≤ 1/16) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (hu : t ≤ γ)
    (hv : ∀ s ∈ Set.Icc (0:ℝ) 1, V s ≤ M)
    (hs : ∀ a b : ℝ, γ ≤ a → γ ≤ b → a+b ≤ 1 →
      (V (a-γ) + M/2) + (V (b-γ) + M/2) ≤
        (V (a+b) + M/2) + (2*poleE γ R + 3*R)) :
    V t ≤ -M/2 + 6*M*γ + 2*poleE γ R + 3*R := by
  let n := ⌊1 / (3*γ)⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff _).2
    ((le_div_iff₀ (by positivity)).2 (by linarith))
  have hn' : (n:ℝ)*(3*γ) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hn'' : 1 ≤ 4*(n:ℝ)*γ := by
    have hl : (1:ℝ) < (n+1:ℝ)*(3*γ) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    linarith
  have hi := latitude_iterate (ψ := fun s => V s + M/2) ht hu hs n hn hn'
  dsimp only at hi
  have hb := hv _ (latitude_bounds ht hu hn hn')
  have he : 0 ≤ poleE γ R := by unfold poleE; positivity
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hnpos
  linarith only [hi, hb, he, hR, mul_le_mul_of_nonneg_left hn'' hM]

theorem high_latitude {M γ R E v e g h : ℝ}
    (hv : v ≤ -M/2 + 6*M*γ + 2*E + 3*R) (he : e ≤ -M/2 + R)
    (hb : -R ≤ g + e + v) (hh : 2*g-M ≤ h) :
    M - (12*M*γ + 4*E + 10*R) ≤ h := by
  linarith

theorem pole_transfer (M γ R : ℝ) :
    2 * (2 * (12*M*γ + 4*poleE γ R + 10*R) + 4*R) + 4*R = poleA M γ R := by
  unfold poleE poleA
  ring

theorem pole_borel (M γ R : ℝ) :
    poleA M γ R + 11 * (R + 3 * poleA M γ R) = 34 * poleA M γ R + 11*R := by
  ring

def poleScale (M R : ℝ) : ℝ := Real.pi * Real.sqrt (2*R/M)

theorem poleScale_sq {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) :
    M * poleScale M R ^ 2 = 2 * Real.pi^2 * R := by
  unfold poleScale
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem pole_large {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R)
    (h : 1/16 < poleScale M R) :
    M < 512 * Real.pi^2 * R ∧ 2*M + R ≤ 25000*R := by
  have hu := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)) hM
  have hm : M < 512 * Real.pi^2 * R := by linarith [poleScale_sq hM hR]
  have hp := pow_le_pow_left₀ Real.pi_pos.le pi_upper.le 2
  exact ⟨hm, by linarith [mul_le_mul_of_nonneg_right hp hR]⟩

theorem pole_optimized {M R B : ℝ} (hM : 0 < M) (hR : 0 < R) (hb : M ≤ B) :
    34 * poleA M (poleScale M R) R + 11*R ≤ 15000*Real.sqrt (B*R) + 25000*R := by
  have hg : 0 < poleScale M R := by unfold poleScale; positivity
  have hs := poleScale_sq hM hR.le
  have he : 96*Real.pi^2*R / poleScale M R = 48*M*poleScale M R := by
    rw [div_eq_iff hg.ne']
    linarith
  have hp := pow_le_pow_left₀ Real.pi_pos.le pi_upper.le 2
  have ht : (34*96*M*poleScale M R)^2 ≤ (15000*Real.sqrt (B*R))^2 := by
    have hB := hM.trans_le hb
    rw [mul_pow 15000, Real.sq_sqrt (by positivity)]
    have hm := congrArg (fun x : ℝ => M*x) hs
    dsimp at hm
    linarith only [hm,
      mul_le_mul_of_nonneg_right hp (mul_pos hM hR).le,
      mul_le_mul_of_nonneg_right hb hR.le, mul_pos hM hR]
  have hu := le_of_sq_le_sq ht (by positivity)
  unfold poleA
  rw [he]
  linarith

theorem real_bootstrap {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R)
    (h : d ≤ 15000*Real.sqrt (d*R) + 25000*R) : d ≤ A₃*R := by
  have hu : 2 * 15000 * Real.sqrt (d*R) ≤ d + 15000^2*R := by
    rw [Real.sqrt_mul hd]
    nlinarith [sq_nonneg (Real.sqrt d - 15000*Real.sqrt R),
      Real.sq_sqrt hd, Real.sq_sqrt hR]
  unfold A₃
  linarith

theorem complex_slice (R : ℝ) :
    4*A₃*R + G₀*(R + 3*(4*A₃*R)) = G₁*R := by
  rw [G₁_eq]
  ring

/-! The infimum envelope needs no measurability of the original function. -/

def envelope {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (L : ℝ) (x : X) : ℝ :=
  ⨅ y, f y + L * dist x y

theorem envelope_spec {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {L A : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, f x - f y ≤ L * dist x y + A) :
    (∀ x, f x - A ≤ envelope f L x ∧ envelope f L x ≤ f x) ∧
      Continuous (envelope f L) := by
  have hb (x : X) : BddBelow (Set.range (fun y => f y + L * dist x y)) := by
    refine ⟨f x - A, ?_⟩
    rintro _ ⟨y, rfl⟩
    change f x - A ≤ f y + L * dist x y
    linarith [hf x y]
  have he (x y : X) : envelope f L x ≤ f y + L * dist x y :=
    ciInf_le (hb x) y
  have hl (x z : X) : envelope f L x - envelope f L z ≤ L * dist x z := by
    letI : Nonempty X := ⟨x⟩
    rw [sub_le_comm]
    apply le_ciInf
    intro y
    linarith [he x y, mul_le_mul_of_nonneg_left (dist_triangle x z y) hL]
  constructor
  · intro x
    letI : Nonempty X := ⟨x⟩
    refine ⟨le_ciInf fun y => ?_, by simpa using he x x⟩
    linarith [hf x y]
  · apply LipschitzWith.continuous (K := ⟨L,hL⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, abs_le]
    exact ⟨by have h := hl y x; rw [dist_comm] at h; change -(L * dist x y) ≤ _; linarith,
      hl x y⟩

theorem local_to_global {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {B A d : ℝ}
    (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B)
    (hl : ∀ x y, dist x y < d → |f x - f y| ≤ A) (x y : X) :
    f x - f y ≤ 2*B/d * dist x y + A := by
  rcases lt_or_ge (dist x y) d with ht | ht
  · exact (le_of_abs_le (hl x y ht)).trans (le_add_of_nonneg_left (by positivity))
  · have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*B/d by positivity)
    rw [div_mul_cancel₀ _ hd.ne'] at hu
    linarith [(abs_le.mp (hb x)).2, (abs_le.mp (hb y)).1]

theorem envelope_frame {x y z a b c R A : ℝ}
    (hf : |x+y+z| ≤ R) (ha : x-A ≤ a ∧ a ≤ x) (hb : y-A ≤ b ∧ b ≤ y)
    (hc : z-A ≤ c ∧ c ≤ z) : |a+b+c| ≤ R + 3*A := by
  rw [abs_le] at hf ⊢
  constructor <;> linarith

end EMG.Constants
