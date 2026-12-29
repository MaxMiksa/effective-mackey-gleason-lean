import EffectiveMackeyGleason.TerminalMix

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.TerminalMix
open Mirror (Tails moment)

variable {r : ℝ} {R L : ℝ → ℝ}

theorem variance_identity (p : Tails r R L) :
    (∫ t in (0:ℝ)..1, y (R t)) =
      y r - 4*(∫ t in (0:ℝ)..1, (R t-r)^2) := by
  have hd : IntervalIntegrable (fun t => R t-r) volume 0 1 :=
    p.integrable.1.sub intervalIntegrable_const
  have hi : IntervalIntegrable (fun t => y r + (4*(1-2*r))*(R t-r)) volume 0 1 :=
    intervalIntegrable_const.add (hd.const_mul _)
  have e : (∫ t in (0:ℝ)..1, (R t-r)^2) =
      (y r - (∫ t in (0:ℝ)..1, y (R t)))/4 := by
    rw [show (fun t => (R t-r)^2) =
        (fun t => (y r + (4*(1-2*r))*(R t-r) - y (R t))/4) by
      funext t; unfold y; ring,
      intervalIntegral.integral_div,integral_sub hi (y_integrable p),
      integral_add intervalIntegrable_const (hd.const_mul _),
      intervalIntegral.integral_const_mul,
      integral_sub p.integrable.1 intervalIntegrable_const,p.mean]
    simp
  linarith only [e]

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {A B : ι → ℝ → ℝ}

theorem variance_average (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (B i)) :
    ∑ i, w i * (∫ t in (0:ℝ)..1, y (A i t)) =
      y r - 4*(∑ i, w i * (∫ t in (0:ℝ)..1, (A i t-r)^2)) := by
  simp only [fun i => variance_identity (tails i),mul_sub,sum_sub_distrib,
    mul_left_comm (w _) (4:ℝ),← mul_sum,← sum_mul,hs,one_mul]

theorem variance_cauchy (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (B i)) :
    3*(∑ i, w i * moment r (A i))^2 ≤
      ∑ i, w i * (∫ t in (0:ℝ)..1, (A i t-r)^2) := by
  linarith only [mean_cauchy hw hs tails,variance_average hs tails]

theorem variance_defect (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (B i)) (d : ι → ℝ)
    (hd : ∀ i, moment r (A i) = 2*d i) :
    ∑ i, w i * (∫ t in (0:ℝ)..1, A i t*(1-A i t)) ≤
      r*(1-r) - 12*(∑ i, w i*d i)^2 := by
  have h := mean_defect hw hs tails d hd
  simp only [y,mul_assoc (4:ℝ),intervalIntegral.integral_const_mul,
    mul_left_comm (w _) (4:ℝ),← mul_sum] at h
  linarith only [h]

/-- The defect estimate is used only linearly in the error. In particular,
no sign assumption on the approximate lower bound is needed. -/
theorem variance_matching (hr : r ∈ Icc (0:ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (B i)) (d : ι → ℝ)
    (hd : ∀ i, moment r (A i) = 2*d i)
    {k δ : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hδ : 0 ≤ δ)
    (h : k*(r*(1-r))/4 - δ ≤ ∑ i, w i*d i) :
    ∑ i, w i * (∫ t in (0:ℝ)..1, A i t*(1-A i t)) ≤
      r*(1-r) - 3/4*k^2*(r*(1-r))^2 + 3*δ/2 := by
  have he := match_error (M := 2*(∑ i, w i*d i)) hk (y_mem hr)
    (show 0 ≤ 4*δ by positivity) (by unfold y; linarith only [h])
  unfold step coeff y at he
  linarith only [he,variance_defect hw hs tails d hd]

theorem variance_cap (hr : r ∈ Icc (0:ℝ) 1) {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
    r*(1-r) - 3/4*k^2*(r*(1-r))^2 ≤ (1-3*k^2/16)/4 := by
  have he := uniform_cap hk hr
  unfold step coeff y at he
  linarith only [he]

end EffectiveMackeyGleason.TerminalMix
