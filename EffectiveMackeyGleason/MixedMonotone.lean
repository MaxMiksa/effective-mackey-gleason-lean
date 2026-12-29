import EffectiveMackeyGleason.MixedEntropy

/-! The minimum of the excess over a balanced range of cut sizes. -/

noncomputable section
namespace EMG.TightCharge.Pairing

theorem excess_reflection (x y : ℝ) : excess x (12 - y) = excess x y := by
  unfold excess H cost
  rw [sub_sub_cancel]
  ring

theorem hasDerivAt_L_comp {f : ℝ → ℝ} {d y : ℝ} (hf : HasDerivAt f d y)
    (hp : 0 < f y) :
    HasDerivAt (fun t => L (f t)) (d * (Real.log (f y) + 1)) y := by
  have h := hf.mul (hf.log hp.ne')
  rw [mul_div_cancel₀ d hp.ne'] at h
  rw [mul_add,mul_one]
  exact h

/-- In the interior of the feasible range the derivative is a logarithm
of a ratio of positive products. -/
theorem excess_hasDerivAt (x y : ℝ) (hx : 0 < x) (ha : x < y) (hb : x < 12 - y) :
    HasDerivAt (excess x)
      (Real.log (((12 - y)^2 * (y - x)) / (y^2 * (12 - y - x)))) y := by
  have hy := hx.trans ha
  have hz := hx.trans hb
  have hu := sub_pos.mpr ha
  have hv := sub_pos.mpr hb
  have idy := hasDerivAt_id' y
  have rev := idy.const_sub 12
  have a := hasDerivAt_L_comp idy hy
  have b := hasDerivAt_L_comp rev hz
  have c := hasDerivAt_L_comp (idy.sub_const x) hu
  have d := hasDerivAt_L_comp (rev.sub_const x) hv
  have ent := ((a.const_sub (L 12)).sub b).sub_const (H 2 x)
  have fee := (((c.div_const 2).const_sub (6 * Real.log 12)).sub
    (d.div_const 2)).sub_const (L x)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hu.ne',Real.log_mul (by positivity) hv.ne',
    Real.log_pow,Real.log_pow]
  convert (ent.sub fee).const_mul 2 using 1
  norm_num
  ring

/-- The difference of the two products factors into a distance to the
midpoint and a term bounded below using the smaller side of the cut. -/
theorem excess_deriv_nonneg (x y : ℝ) (hx : 0 < x) (hl : 5*x ≤ y) (hm : y ≤ 6) :
    0 ≤ deriv (excess x) y := by
  have ha : x < y := by linarith
  have hb : x < 12 - y := by linarith
  have hy := hx.trans ha
  have hv := sub_pos.mpr hb
  have bound : 0 ≤ y * (12-y) - 12*x := by
    nlinarith only [hx,hl,mul_nonneg hy.le (sub_nonneg.mpr hm)]
  have factor : (12-y)^2 * (y-x) - y^2 * (12-y-x) =
      (12-2*y) * (y*(12-y) - 12*x) := by ring
  rw [(excess_hasDerivAt x y hx ha hb).deriv]
  apply Real.log_nonneg
  apply (one_le_div (by positivity)).mpr
  rw [← sub_nonneg,factor]
  exact mul_nonneg (by linarith) bound

theorem excess_left_monotone (x : ℝ) (hx : 0 < x) :
    MonotoneOn (excess x) (Set.Icc (5*x) 6) := by
  have diff (y : ℝ) (h : y ∈ Set.Icc (5*x) 6) : DifferentiableAt ℝ (excess x) y := by
    obtain ⟨hl,hm⟩ := h
    exact (excess_hasDerivAt x y hx (by linarith) (by linarith)).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun y h => (diff y h).continuousAt.continuousWithinAt)
    (fun y h => (diff y (interior_subset h)).differentiableWithinAt) ?_
  intro y h
  obtain ⟨hl,hm⟩ := interior_subset h
  exact excess_deriv_nonneg x y hx hl hm

theorem symmetric_bound (x y : ℝ) (hx : 0 < x) (hu : x ≤ 1)
    (hl : 5*x ≤ y) (hr : y ≤ 7*x) : excess x (5*x) ≤ excess x y := by
  have mono := excess_left_monotone x hx
  have start : 5*x ∈ Set.Icc (5*x) 6 := ⟨le_rfl,by linarith⟩
  by_cases hm : y ≤ 6
  · exact mono start ⟨hl,hm⟩ hl
  · have low : 5*x ≤ 12-y := by linarith
    rw [← excess_reflection x y]
    exact mono start ⟨low,by linarith⟩ low

end EMG.TightCharge.Pairing
