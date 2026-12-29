import EffectiveMackeyGleason.JointInterpolation

/-! Real penalty and endpoint majorants at a common dual multiplier. -/

open MeasureTheory intervalIntegral
noncomputable section
namespace EffectiveMackeyGleason.Joint

def charge (t : ℕ) (y : ℝ) := 8192*(t:ℝ)*20*y*(1024-y)/41984

theorem penalty_le (t i : ℕ) (hi : i ≤ 512) :
    (penalty i (8192*t):ℝ) ≤ charge t i := by
  let n := 8192*t*20*i*(1024-i)
  have hn : ((n/41984:ℕ):ℝ)*41984 ≤ (n:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n 41984
  unfold charge
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 41984)).mpr
  apply hn.trans
  dsimp [n]
  rw [Nat.cast_mul, Nat.cast_sub (by omega : i ≤ 1024)]
  push_cast
  exact le_rfl

theorem charge_mix (t i : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    mix z (charge t i) (charge t (i+1)) ≤ charge t (i+z) := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (mul_nonneg hz (sub_nonneg.mpr hz'))
  unfold mix charge
  linarith only [h]

theorem charge_scale (t : ℕ) (r : ℝ) :
    charge t (1024*r) / 536870912 = ((t:ℝ)/64)*(20/41)*r*(1-r) := by
  unfold charge
  ring

theorem endpoint_integral (g i t : ℕ) (hi : i ≤ 512) (ht : 0 < t) :
    (∫ u in (0:ℝ)..1, roof g i (8192*t) u) ≤
      2*(bound g i t:ℝ) + charge t i := by
  have he : gross g i (8192*t) ≤ 2*bound g i t + penalty i (8192*t) := by
    change gross g i (8192*t) ≤
      2*((gross g i (8192*t) - penalty i (8192*t) + 1)/2) + penalty i (8192*t)
    omega
  have hr : (gross g i (8192*t):ℝ) ≤ 2*(bound g i t:ℝ) + penalty i (8192*t) := by
    exact_mod_cast he
  exact (roof_integral g i t ht).trans (hr.trans (add_le_add le_rfl (penalty_le t i hi)))

def cover (g i t : ℕ) (z u : ℝ) :=
  mix z (roof g i (8192*t) u) (roof g (i+1) (8192*t) u) / 536870912

theorem continuous_cover (g i t : ℕ) (z : ℝ) : Continuous (cover g i t z) := by
  unfold cover mix
  exact ((continuous_const.mul (continuous_roof _ _ _)).add
    (continuous_const.mul (continuous_roof _ _ _))).div_const _

theorem cover_bound (g i t : ℕ) {z r u x : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (he : 1024*r = i+z) (hu : 0 ≤ u) (hx : 0 ≤ x) (hx' : x ≤ r) :
    (potential g (r-x) + potential g (r+x))/2 + (t:ℝ)/64*u*x ≤ cover g i t z u := by
  have h := strip_roof g (8192*t) i (y := 512*(r-x)) (w := 512*(r+x)) hu
    (by linarith) (by linarith) hz hz' (by linarith)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  unfold potential cover
  linarith only [h]

theorem Certified.cover_integral {g d v h p i : ℕ} (s : Certified g d v h p)
    (hi : i < 512) {z r : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (he : 1024*r = i+z) :
    (∫ u in (0:ℝ)..1, cover g i (price d i) z u) ≤
      potential h r + (price d i:ℝ)/64*(20/41)*r*(1-r) := by
  obtain ⟨ht, _, h₀, h₁⟩ := s.common i hi
  let t := price d i
  have aux (j : ℕ) (hj : j ≤ 512) (hb : bound g j t ≤ value v j) :
      (∫ u in (0:ℝ)..1, roof g j (8192*t) u) ≤ 2*(value v j:ℝ) + charge t j := by
    apply (endpoint_integral g j t hj ht).trans
    have h' : (bound g j t:ℝ) ≤ value v j := by exact_mod_cast hb
    linarith
  have hmix := mix_mono hz hz' (aux i (by omega) h₀) (aux (i+1) hi h₁)
  rw [Nat.cast_add_one] at hmix
  have hc := s.compressed hi hz hz'
  rw [← he, show 1024*r/2 = 512*r by ring] at hc
  have hp := charge_mix t i hz hz'
  rw [← he] at hp
  unfold cover mix
  rw [intervalIntegral.integral_div, integral_add
    ((continuous_const.mul (continuous_roof _ _ _)).intervalIntegrable 0 1)
    ((continuous_const.mul (continuous_roof _ _ _)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← charge_scale]
  unfold potential
  unfold mix at hmix hc hp
  dsimp [t] at hmix hp
  linarith only [hmix, hc, hp]

end EffectiveMackeyGleason.Joint
