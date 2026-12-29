import EffectiveMackeyGleason.TerminalMixIntegral

open Set Finset
noncomputable section
namespace EffectiveMackeyGleason.TerminalMix
open Mirror (Tails moment h)

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {A L : ι → ℝ → ℝ} {r : ℝ}

theorem mean_support (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (L i)) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2))
    {z δ : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hδ : 0 ≤ δ)
    (hmean : ∑ i, w i * (∫ t in (0:ℝ)..1, y (A i t)) ≤ z + δ) :
    ∑ i, w i * (∫ t in (0:ℝ)..1, profile a (A i t)) ≤ step a z / 2 + δ/2 := by
  have e := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (integral_support (tails i) ha z) (hw i)
  refine e.trans ?_
  rw [show (∑ i, w i * (step a z / 2 + (1-2*a*z)/2 *
      ((∫ t in (0:ℝ)..1, y (A i t))-z))) =
      step a z / 2 + (1-2*a*z)/2 * ((∑ i, w i * (∫ t in (0:ℝ)..1, y (A i t)))-z) by
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      mul_left_comm (w _) ((1-2*a*z)/2),← sum_mul,← mul_sum,hs,one_mul]]
  have hp : 0 ≤ (1-2*a*z)/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hz.2 ha.1,ha.2]
  have hu : (1-2*a*z)/2 ≤ 1/2 := by nlinarith [mul_nonneg ha.1 hz.1]
  apply add_le_add le_rfl
  exact ((mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr hmean) hp).trans
    ((mul_le_mul_of_nonneg_right hu hδ).trans_eq (show (1:ℝ)/2 * δ = δ/2 by ring)))

def coeff (k : ℝ) := 3/16*k^2

theorem coeff_mem {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : coeff k ∈ Icc (0:ℝ) (1/2) := by
  unfold coeff
  exact ⟨by positivity,by nlinarith [hk.1,hk.2]⟩

/-- A tangent to the square incurs a uniform linear error even if the
estimated lower bound for the mean moment is negative. -/
theorem match_error {k x M δ : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hδ : 0 ≤ δ) (hM : k*x/8-δ/2 ≤ M) :
    x-12*M^2 ≤ step (coeff k) x + 3*δ/2 := by
  have h0 := mul_nonneg hk.1 hx.1
  have h1 : k*x ≤ 1 := mul_le_one₀ hk.2 hx.1 hx.2
  unfold step coeff
  linarith only [sq_nonneg (M-k*x/8),mul_le_mul_of_nonneg_left hM h0,
    mul_le_mul_of_nonneg_right h1 hδ]

theorem matched_integral (hr : r ∈ Icc (0:ℝ) 1)
    {k δ a : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hδ : 0 ≤ δ) (ha : a ∈ Icc (0:ℝ) (1/2))
    (q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ (1-k)*(r*(1-r)) + δ) :
    ∑ i, w i * (∫ t in (0:ℝ)..1, profile a (A i t)) ≤
      step a (step (coeff k) (y r)) / 2 + 3*δ/4 := by
  have hm : k*y r/8-δ/2 ≤ ∑ i, w i * moment r (A i) := by
    simp only [hmom,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,
      ← sum_mul,hs,one_mul]
    unfold y
    linarith only [hq]
  have hmean := (mean_cauchy hw hs tails).trans (match_error hk (y_mem hr) hδ hm)
  exact (mean_support hw hs tails ha (step_mem (coeff_mem hk) (y_mem hr))
    (by positivity) hmean).trans_eq (by ring)

theorem matched_grid (hr : r ∈ Icc (0:ℝ) 1)
    {k a : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) (1/2))
    {m : ℕ} (hm : 0 < m)
    (q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ (1-k)*(r*(1-r)) + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * grid m (profile a) (A i) ≤
      step a (step (coeff k) (y r)) / 2 + 1/(m:ℝ) := by
  have e := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (profile_grid ha hm (tails i).range (tails i).decreasing
      (profile_integrable (tails i) ha)) (hw i)
  simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul] at e
  have hc := matched_integral hr hk (by positivity) ha q hw hs tails hmom hq
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by positivity
  have hδ : 1/(4*(m:ℝ)^3) ≤ 1/(4*(m:ℝ)) := by
    gcongr
    exact le_self_pow₀ h1 (by decide)
  rw [show 1/(4*(m:ℝ)) = (1/4)*(1/(m:ℝ)) by ring] at hδ
  rw [show (1/2:ℝ)/(m:ℝ) = 1/2*(1/(m:ℝ)) by ring] at e
  linarith only [e,hc,hδ,show 0 ≤ 1/(m:ℝ) by positivity]

theorem mix_bound (hr : r ∈ Icc (0:ℝ) 1) :
    f (f (y r)) / 2 ≤ 69362/100000 * h r := by
  unfold Mirror.h Mirror.power
  change _ ≤ 69362/100000 * (y r ^ (2/3:ℝ) / 2)
  linarith only [bound (y_mem hr)]

theorem alpha_mem : alpha ∈ Icc (0:ℝ) (1/2) := by norm_num [alpha]

theorem penultimate (hr : r ∈ Icc (0:ℝ) 1) {m : ℕ} (hm : 0 < m)
    (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128 + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * grid m (profile alpha) (A i) ≤ 69362/100000*h r + 1/(m:ℝ) := by
  refine (matched_grid hr (show (127:ℝ)/128 ∈ Icc (0:ℝ) 1 by norm_num)
    alpha_mem hm q hw hs tails hmom (by linarith only [hq])).trans ?_
  exact add_le_add (mix_bound hr) le_rfl

theorem last (hr : r ∈ Icc (0:ℝ) 1) {m : ℕ} (hm : 0 < m)
    (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128 + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * grid m (profile 0) (A i) ≤ profile alpha r + 1/(m:ℝ) := by
  refine (matched_grid hr (show (127:ℝ)/128 ∈ Icc (0:ℝ) 1 by norm_num)
    (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num) hm q hw hs tails hmom
    (by linarith only [hq])).trans_eq ?_
  simp [step,profile,alpha,coeff]

theorem variance_profile (x : ℝ) : profile 0 x = 2*x*(1-x) := by
  rw [profile_zero]
  unfold y
  ring

theorem uniform_cap {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    step (coeff k) (y r) ≤ 1-3*k^2/16 := by
  have hs := (step_slope (coeff_mem hk) (y_mem hr)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) (y_mem hr).2).1
  exact (sub_nonneg.mp hs).trans_eq (by unfold step coeff; ring)

theorem pure_absorption (hr : r ∈ Icc (0:ℝ) 1) {m : ℕ} (hm : 0 < m)
    (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128 + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * grid m (profile 0) (A i) ≤ (1-alpha)/2 + 1/(m:ℝ) := by
  refine (last hr hm w q hw hs A L tails hmom hq).trans (add_le_add ?_ le_rfl)
  unfold profile
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (uniform_cap (show (127:ℝ)/128 ∈ Icc (0:ℝ) 1 by norm_num) hr).trans_eq
    (by unfold alpha; ring)

theorem joint_absorption (hr : r ∈ Icc (0:ℝ) 1) {m : ℕ} (hm : 0 < m)
    (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/15 + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * grid m (profile 0) (A i) ≤ (1-3*(14/15)^2/16)/2 + 1/(m:ℝ) := by
  have hk : (14:ℝ)/15 ∈ Icc (0:ℝ) 1 := by norm_num
  refine (matched_grid hr hk (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num)
    hm q hw hs tails hmom (by linarith only [hq])).trans (add_le_add ?_ le_rfl)
  rw [show ∀ x, step 0 x = x by intro x; simp [step]]
  exact div_le_div_of_nonneg_right (uniform_cap hk hr) (by norm_num)

theorem absorption_strict :
    1-alpha < 1 ∧ (1:ℝ)-3*(14/15)^2/16 < 1 := by norm_num [alpha]

theorem f_mono : MonotoneOn f (Icc (0:ℝ) 1) :=
  fun _ hx _ hz h => sub_nonneg.mp (step_slope alpha_mem hx hz h).1

theorem f_lipschitz : LipschitzOnWith 1 f (Icc (0:ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx z hz
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total x z with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (f_mono hx hz h)),abs_of_nonpos (sub_nonpos.mpr h)]
    change -(step alpha x - step alpha z) ≤ _
    linarith only [(step_slope alpha_mem hx hz h).2]
  rw [abs_of_nonneg (sub_nonneg.mpr (f_mono hz hx h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact (step_slope alpha_mem hz hx h).2

theorem f_concave : ConcaveOn ℝ (Icc (0:ℝ) 1) f := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ z _ a b ha hb hab
  simp only [smul_eq_mul]
  have hx := mul_le_mul_of_nonneg_left (step_support alpha_mem.1 x (a*x+b*z)) ha
  have hz := mul_le_mul_of_nonneg_left (step_support alpha_mem.1 z (a*x+b*z)) hb
  unfold f
  linarith only [hx,hz,congrArg (fun u => u * step alpha (a*x+b*z)) hab,
    congrArg (fun u => u * ((1-2*alpha*(a*x+b*z))*(a*x+b*z))) hab]

theorem block_factors :
    (870015/1000000:ℝ)^4 < 574/1000 ∧
    (870015/1000000:ℝ)*(69362/100000) < 604/1000 := by norm_num

end EffectiveMackeyGleason.TerminalMix
