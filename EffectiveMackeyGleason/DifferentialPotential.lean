import EffectiveMackeyGleason.SignedRoot
import EffectiveMackeyGleason.DifferentialSpectral

noncomputable section
namespace EMG.Differential
open Matrix Finset MeasureTheory Filter Topology SignedRoot
open scoped Matrix.L2OpNorm
variable {n : ℕ}
set_option maxHeartbeats 1000000


theorem scalar_continuous : Continuous SignedRoot.scalar := by
  have e : SignedRoot.scalar = fun x => Real.sqrt x - Real.sqrt (-x) := by
    funext x
    unfold SignedRoot.scalar
    split
    · rename_i h
      rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h), sub_zero]
    · rename_i h
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), zero_sub]
  rw [e]
  fun_prop

theorem potential_scalar (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y| * Real.sqrt |y|) ((3/2) * SignedRoot.scalar x) x := by
  have pos (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun z : ℝ => z * Real.sqrt z) ((3/2) * Real.sqrt y) y := by
    convert (hasDerivAt_id' y).mul (Real.hasDerivAt_sqrt hy.ne') using 1
    have h := Real.sqrt_pos.2 hy
    field_simp
    nlinarith [Real.sq_sqrt hy.le]
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have h := (pos (-x) (by linarith)).comp x (hasDerivAt_id' x).neg
    simp only [SignedRoot.scalar, if_neg (not_le.mpr hx), mul_neg, mul_one] at h ⊢
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [abs_of_neg hy]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope]
    have h := (scalar_continuous.continuousAt (x := 0)).continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ)
    rw [show (3:ℝ)/2 * SignedRoot.scalar 0 = SignedRoot.scalar 0 by simp [SignedRoot.scalar]]
    refine h.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn : y ≠ 0 := hy
    rw [slope_def_field]
    simp only [abs_zero, zero_mul, sub_zero,  ]
    rw [eq_div_iff hn]
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp [SignedRoot.scalar, not_le.mpr hl, abs_of_neg hl, mul_comm]
    · simp [SignedRoot.scalar, hl.le, abs_of_pos hl, mul_comm]
  · rw [SignedRoot.scalar, if_pos hx.le]
    apply (pos x hx).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [abs_of_pos hy]

theorem potential_derivative (a : ℝ → M n) (ha : ∀ t, (a t).IsHermitian)
    (ca : Continuous a) (d : M n) (t : ℝ)
    (hd : ∀ s, a s - a t = (s-t) • d) :
    HasDerivAt (fun s => tau (fc (ha s) (fun x => |x| * Real.sqrt |x|)))
      ((3/2) * tau (fc (ha t) SignedRoot.scalar * d)) t := by
  have h := trace_derivative a ha ca d 1 t hd _ (fun x => (potential_scalar x).differentiableAt)
  simp only [rot_one, Matrix.one_mul] at h
  convert h using 1
  rw [← tau_rot (ha t).eigenvectorUnitary, rot_mul, fc_basic, ← tau_smul]
  unfold tau
  congr 2
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  simp [diff, diag, diagonal_mul, dslope_same, (potential_scalar _).deriv,
    Complex.real_smul, mul_assoc]

theorem square_scalar (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have h := (hasDerivAt_id' x).mul (hasDerivAt_id' x).neg
    rw [abs_of_neg hx, show 2 * -x = 1 * -x + x * -1 by ring]
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [abs_of_neg hy]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope, abs_zero, mul_zero]
    have h : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_id.abs.continuousAt (x := (0:ℝ))).continuousWithinAt
        (s := ({0} : Set ℝ)ᶜ) |>.tendsto
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    simp [mul_div_cancel_left₀ _ (show y ≠ 0 from hy)]
  · rw [abs_of_pos hx, show 2*x = 1*x+x*1 by ring]
    apply ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [abs_of_pos hy]

end EMG.Differential
