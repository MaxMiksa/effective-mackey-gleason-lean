import Mathlib.Tactic

noncomputable section
namespace EffectiveMackeyGleason.TerminalMix

open Set

def y (r : ℝ) := 4*r*(1-r)
def alpha : ℝ := 3/16*(127/128)^2
def step (a x : ℝ) := x - a*x^2
def f := step alpha

theorem y_mem {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : y r ∈ Icc (0:ℝ) 1 := by
  unfold y
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hr.1) (sub_nonneg.mpr hr.2)
  · nlinarith [sq_nonneg (2*r-1)]

theorem step_support {a : ℝ} (ha : 0 ≤ a) (x z : ℝ) :
    step a x ≤ step a z + (1-2*a*z)*(x-z) := by
  unfold step
  nlinarith [mul_nonneg ha (sq_nonneg (x-z))]

theorem step_slope {a x z : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2))
    (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (h : x ≤ z) :
    0 ≤ step a z - step a x ∧ step a z - step a x ≤ z-x := by
  have hb : 0 ≤ a*(x+z) := mul_nonneg ha.1 (add_nonneg hx.1 hz.1)
  have hu : a*(x+z) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx.2 hz.2) ha.1, ha.2]
  unfold step
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) hb,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

theorem step_mem {a x : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2))
    (hx : x ∈ Icc (0:ℝ) 1) : step a x ∈ Icc (0:ℝ) 1 := by
  have h := step_slope ha (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) hx hx.1
  rw [show step a 0 = 0 by simp [step],sub_zero,sub_zero] at h
  exact ⟨h.1,h.2.trans hx.2⟩

/-- The tangent at a rational point dominates the entire polynomial.
Only the cubic through quintic terms of the divided remainder are positive. -/
theorem polynomial_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t - 2*alpha*t^4 + 2*alpha^2*t^7 - alpha^3*t^10 < 69362/100000 := by
  let c : ℝ := 97084/100000
  let a := alpha
  let b := c - 2*a*c^4 + 2*a^2*c^7 - a^3*c^10
  let d := 1 - 8*a*c^3 + 14*a^2*c^6 - 10*a^3*c^9
  let Q : ℝ :=
    ((-2*a)*3*c^2 + (2*a^2)*6*c^5 + (-a^3)*9*c^8)*t^0 +
    ((-2*a)*2*c^1 + (2*a^2)*5*c^4 + (-a^3)*8*c^7)*t^1 +
    ((-2*a)*1*c^0 + (2*a^2)*4*c^3 + (-a^3)*7*c^6)*t^2 +
    ((2*a^2)*3*c^2 + (-a^3)*6*c^5)*t^3 +
    ((2*a^2)*2*c^1 + (-a^3)*5*c^4)*t^4 +
    ((2*a^2)*1*c^0 + (-a^3)*4*c^3)*t^5 +
    ((-a^3)*3*c^2)*t^6 +
    ((-a^3)*2*c^1)*t^7 +
    ((-a^3)*1*c^0)*t^8
  have hQ : Q ≤ 0 := by
    norm_num [Q,a,alpha,c]
    linarith only [ht.1, sq_nonneg t, (show t^3 ≤ 1 from pow_le_one₀ ht.1 ht.2),
      (show t^4 ≤ 1 from pow_le_one₀ ht.1 ht.2), (show t^5 ≤ 1 from pow_le_one₀ ht.1 ht.2),
      pow_nonneg ht.1 6, pow_nonneg ht.1 7, pow_nonneg ht.1 8]
  have hd : d ≤ 0 := by norm_num [d,a,alpha,c]
  have hb : b-d*c < 69362/100000 := by norm_num [b,d,a,alpha,c]
  calc
    _ = b+d*(t-c)+(t-c)^2*Q := by
      change t - 2*a*t^4 + 2*a^2*t^7 - a^3*t^10 = _
      unfold b d Q
      ring
    _ ≤ b+d*(t-c) := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (t-c)) hQ)
    _ = b-d*c+d*t := by ring
    _ ≤ b-d*c := add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hd ht.1)
    _ < _ := hb

theorem strict_bound {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    f (f x) < 69362/100000 * x^(2/3:ℝ) := by
  let t := x^((3:ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hx.1 _
  have ht3 : t^3 = x := by
    simpa [t] using Real.rpow_inv_natCast_pow hx.1.le (by decide : (3:ℕ) ≠ 0)
  have ht1 : t ≤ 1 := by
    by_contra! h
    exact (not_lt.mpr (ht3.le.trans hx.2)) (one_lt_pow₀ h (by decide))
  have ht2 : t^2 = x^(2/3:ℝ) := by
    unfold t
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    norm_num
  rw [← ht2]
  calc
    _ = (t - 2*alpha*t^4 + 2*alpha^2*t^7 - alpha^3*t^10)*t^2 := by
      rw [← ht3]
      unfold f step
      ring
    _ < _ := mul_lt_mul_of_pos_right (polynomial_bound ⟨ht.le,ht1⟩) (by positivity)

theorem bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    f (f x) ≤ 69362/100000 * x^(2/3:ℝ) := by
  rcases hx.1.eq_or_lt with e | h
  · rw [← e]
    norm_num [f,step,Real.zero_rpow]
  exact (strict_bound ⟨h,hx.2⟩).le

end EffectiveMackeyGleason.TerminalMix
