import EffectiveMackeyGleason.TerminalMixGrid
import EffectiveMackeyGleason.Mirror

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.TerminalMix
open Mirror (Tails moment)

variable {r : ℝ} {R L : ℝ → ℝ}

theorem profile_integrable (p : Tails r R L) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) :
    IntervalIntegrable (fun t => profile a (R t)) volume 0 1 := by
  have hc : Continuous (profile a) := by unfold profile step y; fun_prop
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  refine (intervalIntegrable_const :
    IntervalIntegrable (fun _ => (1:ℝ)/2) volume 0 1).1.mono'
    (hc.comp_aestronglyMeasurable p.integrable.1.1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hs := profile_mem ha (p.range t ⟨ht.1.le,ht.2⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact hs.2

theorem profile_zero (x : ℝ) : profile 0 x = y x / 2 := by simp [profile,step]

theorem y_integrable (p : Tails r R L) : IntervalIntegrable (fun t => y (R t)) volume 0 1 := by
  have hi := (profile_integrable p (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num)).const_mul 2
  convert hi using 1
  funext t
  rw [profile_zero]
  ring

theorem kernel_norm :
    (∫ t in (0:ℝ)..1, (1-2*t)^2) = 1/3 := by
  have h₁ : IntervalIntegrable (fun t : ℝ => 4*t) volume 0 1 := (by fun_prop : Continuous (fun t : ℝ => 4*t)).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun t : ℝ => 4*t^2) volume 0 1 := (by fun_prop : Continuous (fun t : ℝ => 4*t^2)).intervalIntegrable 0 1
  rw [show (fun t : ℝ => (1-2*t)^2) = (fun t => 1-4*t+4*t^2) by funext t; ring,
    integral_add (intervalIntegrable_const.sub h₁) h₂,
    integral_sub intervalIntegrable_const h₁, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const_mul,
    integral_pow,smul_eq_mul]
  norm_num

/-- Completing the square before averaging keeps the same test slope for all cuts. -/
theorem cauchy_support (p : Tails r R L) (s : ℝ) :
    (∫ t in (0:ℝ)..1, y (R t)) ≤ y r - 8*s*moment r R + 4*s^2/3 := by
  have hR := p.integrable.1
  have hD : IntervalIntegrable (fun t => R t-r) volume 0 1 := hR.sub intervalIntegrable_const
  have hM : IntervalIntegrable (fun t => (R t-r)*(1-2*t)) volume 0 1 :=
    hD.mul_continuousOn (by fun_prop)
  have hK : IntervalIntegrable (fun t : ℝ => (1-2*t)^2) volume 0 1 := (by fun_prop : Continuous (fun t : ℝ => (1-2*t)^2)).intervalIntegrable 0 1
  calc
    _ ≤ ∫ t in (0:ℝ)..1, y r + (4*(1-2*r))*(R t-r) -
        (8*s)*((R t-r)*(1-2*t)) + (4*s^2)*(1-2*t)^2 := by
      apply integral_mono_on zero_le_one (y_integrable p)
        (((intervalIntegrable_const.add (hD.const_mul _)).sub (hM.const_mul _)).add
          (hK.const_mul _))
      intro t _
      unfold y
      linarith only [sq_nonneg (R t-r-s*(1-2*t))]
    _ = _ := by
      rw [integral_add ((intervalIntegrable_const.add (hD.const_mul _)).sub
          (hM.const_mul _)) (hK.const_mul _),
        integral_sub (intervalIntegrable_const.add (hD.const_mul _)) (hM.const_mul _),
        integral_add intervalIntegrable_const (hD.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_sub hR intervalIntegrable_const,
        p.mean,kernel_norm]
      unfold moment
      simp only [intervalIntegral.integral_const,smul_eq_mul]
      ring

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {A B : ι → ℝ → ℝ}

theorem mean_cauchy (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (B i)) :
    ∑ i, w i * (∫ t in (0:ℝ)..1, y (A i t)) ≤
      y r - 12*(∑ i, w i * moment r (A i))^2 := by
  let s := 3*(∑ i, w i * moment r (A i))
  have e := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (cauchy_support (tails i) s) (hw i)
  refine e.trans_eq ?_
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,hs,one_mul,mul_left_comm (w _) (8*s),← mul_sum]
  unfold s
  ring

theorem mean_defect (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (B i)) (d : ι → ℝ)
    (hd : ∀ i, moment r (A i) = 2*d i) :
    ∑ i, w i * (∫ t in (0:ℝ)..1, y (A i t)) ≤ y r - 48*(∑ i, w i*d i)^2 := by
  refine (mean_cauchy hw hs tails).trans_eq ?_
  simp only [hd,mul_left_comm (w _) (2:ℝ),← mul_sum]
  ring

theorem integral_support (p : Tails r R L) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) (z : ℝ) :
    (∫ t in (0:ℝ)..1, profile a (R t)) ≤
      step a z / 2 + ((1-2*a*z)/2)*((∫ t in (0:ℝ)..1, y (R t))-z) := by
  have hi := y_integrable p
  have hj : IntervalIntegrable (fun t => y (R t)-z) volume 0 1 :=
    hi.sub intervalIntegrable_const
  calc
    _ ≤ ∫ t in (0:ℝ)..1, step a z / 2 + ((1-2*a*z)/2)*(y (R t)-z) := by
      apply integral_mono_on zero_le_one (profile_integrable p ha)
        (intervalIntegrable_const.add (hj.const_mul _))
      intro t _
      unfold profile
      linarith only [step_support ha.1 (y (R t)) z]
    _ = _ := by
      rw [integral_add intervalIntegrable_const (hj.const_mul _),
        intervalIntegral.integral_const_mul, integral_sub hi intervalIntegrable_const]
      simp

end EffectiveMackeyGleason.TerminalMix
