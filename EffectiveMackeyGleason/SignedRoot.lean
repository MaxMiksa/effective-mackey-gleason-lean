import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import EffectiveMackeyGleason.Potentials

noncomputable section
namespace EMG.SignedRoot

def coefficient : ℝ := 4 / Real.sqrt 3

theorem coefficient_pos : 0 < coefficient := by
  unfold coefficient
  positivity

theorem coefficient_le : coefficient ≤ 4 := by
  have h : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold coefficient
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 3)).2
  linarith

theorem derivative_square (p n z : ℝ) (hz : z ^ 2 = p * n) :
    (2 * (p + n - z)) ^ 2 - 3 * (p - n) ^ 2 = (p + n - 4 * z) ^ 2 := by
  linear_combination -12 * hz

theorem contribution {p n c : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n)
    (hc : c ^ 2 ≤ (p / 2) * (n / 2)) :
    Real.sqrt 3 * |p - n| ≤ 2 * (p + n) - 4 * c := by
  let z := Real.sqrt (p * n)
  have hz : z ^ 2 = p * n := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hcz : 2 * c ≤ z := by nlinarith
  have hs : 0 ≤ 2 * (p + n - z) := by
    nlinarith [sq_nonneg (p - n), mul_nonneg hp hn]
  suffices Real.sqrt 3 * |p - n| ≤ 2 * (p + n - z) by linarith
  apply le_of_sq_le_sq _ hs
  rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith [derivative_square p n z hz, sq_nonneg (p + n - 4 * z)]

/-- The two trace pairings with the positive and negative parts of the path,
and the integrated mixed term for one sign of the direction. -/
structure Block where
  p : ℝ
  n : ℝ
  c : ℝ
  pos : 0 ≤ p
  neg : 0 ≤ n
  cs : c ^ 2 ≤ (p / 2) * (n / 2)

def Block.rate (a : Block) : ℝ := 2 * (a.p + a.n) - 4 * a.c

theorem Block.lower (a : Block) : Real.sqrt 3 * |a.p - a.n| ≤ a.rate :=
  contribution a.pos a.neg a.cs

/-- Sign testing of the divided difference along the affine segment.
The slope is the squared Hilbert distance, and the intercept is the
pairing of the direction with the initial point. -/
structure TracePath (slope distance : ℝ) where
  test : ℝ → ℝ
  intercept : ℝ
  endpoint : test 1 - test 0 ≤ distance
  split : ∀ t : ℝ, ∃ a b : Block,
    a.p - a.n - (b.p - b.n) = intercept + t * slope ∧
    HasDerivAt test (a.rate + b.rate) t

theorem TracePath.rate_bounds {s d : ℝ} (a : TracePath s d) (t : ℝ) :
    ∃ r, HasDerivAt a.test r t ∧
      Real.sqrt 3 * (a.intercept + t * s) ≤ r ∧
      -(Real.sqrt 3 * (a.intercept + t * s)) ≤ r := by
  obtain ⟨b, c, he, hd⟩ := a.split t
  refine ⟨_, hd, ?_⟩
  rw [← he, mul_sub]
  have aux (x : Block) := abs_le.mp (show |Real.sqrt 3 * (x.p - x.n)| ≤ x.rate by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact x.lower)
  constructor <;> linarith [aux b, aux c]

/-- Reflect the first half of the segment to cancel the intercept. -/
theorem TracePath.estimate {s d : ℝ} (a : TracePath s d) : s ≤ coefficient * d := by
  let f := fun t : ℝ => a.test t - a.test (1 - t) - Real.sqrt 3 * s * (t - 1 / 2) ^ 2
  have h (t : ℝ) : ∃ r, HasDerivAt f r t ∧ 0 ≤ r := by
    obtain ⟨r, hr, h₁, _⟩ := a.rate_bounds t
    obtain ⟨u, hu, _, h₂⟩ := a.rate_bounds (1 - t)
    have hrev : HasDerivAt (fun v : ℝ => a.test (1 - v)) (u * -1) t :=
      hu.comp t ((hasDerivAt_id' t).const_sub 1)
    have hs := (((hasDerivAt_id' t).sub_const (1 / 2)).pow 2).const_mul (Real.sqrt 3 * s)
    refine ⟨_, (hr.sub hrev).sub hs, ?_⟩
    norm_num
    linarith
  have mono : MonotoneOn f (Set.Icc (1 / 2) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (h x).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x _ => (h x).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x _
      rw [(h x).choose_spec.1.deriv]
      exact (h x).choose_spec.2
  have hm := mono (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  dsimp [f] at hm
  norm_num at hm
  unfold coefficient
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
  linarith [a.endpoint]


open MeasureTheory

/-- The scalar kernel in the mixed-sign divided difference. -/
theorem mixed_kernel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ u : ℝ in Set.Ioi 0, (x * Real.exp (-u * x)) * (y * Real.exp (-u * y))) =
      x * y / (x + y) := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he]
  have hn : -(x + y) < 0 := by linarith
  have eq (u : ℝ) : (x * Real.exp (-u * x)) * (y * Real.exp (-u * y)) =
      (x * y) * Real.exp (-(x + y) * u) := by
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf
  simp_rw [eq]
  rw [integral_const_mul, integral_exp_mul_Ioi hn]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, ← mul_div_assoc, mul_one]

theorem mixed_divided_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * |x| - (-y) * |-y|) / (x - -y) =
      x + y - 2 * ∫ u : ℝ in Set.Ioi 0, (x * Real.exp (-u * x)) * (y * Real.exp (-u * y)) := by
  rw [mixed_kernel hx hy, abs_neg, abs_of_nonneg hx, abs_of_nonneg hy, sub_neg_eq_add]
  by_cases h : x + y = 0
  · have h₁ : x = 0 := by linarith
    have h₂ : y = 0 := by linarith
    simp [h₁, h₂]
  field_simp
  ring

def heat (x u : ℝ) : ℝ := |x| ^ 2 * Real.exp ((-2 * |x|) * u)

theorem heat_pos (x u : ℝ) : 0 ≤ heat x u := by unfold heat; positivity

theorem heat_integrable (x : ℝ) : IntegrableOn (heat x) (Set.Ioi 0) := by
  by_cases h : x = 0
  · subst x
    unfold heat
    simp [IntegrableOn]
  have hn : -2 * |x| < 0 := by have := abs_pos.mpr h; linarith
  exact (integrableOn_exp_mul_Ioi hn 0).const_mul _

theorem heat_total (x : ℝ) : (∫ u : ℝ in Set.Ioi 0, heat x u) = |x| / 2 := by
  by_cases h : x = 0
  · simp [h, heat]
  have hp := abs_pos.mpr h
  have hn : -2 * |x| < 0 := by linarith
  unfold heat
  rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero]
  field_simp
  ring_nf
  rw [sq_abs]

/-- A positive spectral measure, with its first absolute moment. -/
structure Spectrum (p : ℝ) where
  μ : Measure ℝ
  [finite : IsFiniteMeasure μ]
  first : Integrable (fun x : ℝ => |x|) μ
  moment : (∫ x : ℝ, |x| ∂μ) = p

namespace Spectrum
variable {p : ℝ} (a : Spectrum p)

def profile (u : ℝ) := ∫ x, heat x u ∂a.μ

theorem profile_nonneg (u : ℝ) : 0 ≤ a.profile u :=
  integral_nonneg (fun x => heat_pos x u)

theorem joint : Integrable (Function.uncurry heat)
    (a.μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have h : Continuous (Function.uncurry heat) := by
    unfold Function.uncurry heat
    fun_prop
  apply (integrable_prod_iff h.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall heat_integrable, ?_⟩
  change Integrable (fun x => ∫ u : ℝ in Set.Ioi 0, ‖heat x u‖) a.μ
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (heat_pos _ _), heat_total]
  exact a.first.div_const _

theorem profile_integrable : IntegrableOn a.profile (Set.Ioi 0) := by
  letI := a.finite
  exact a.joint.integral_prod_right

theorem profile_total : (∫ u in Set.Ioi 0, a.profile u) = p / 2 := by
  letI := a.finite
  unfold profile
  rw [← integral_integral_swap (f := heat) a.joint]
  simp_rw [heat_total]
  rw [integral_div, a.moment]

end Spectrum

/-- Integral Cauchy--Schwarz from positivity of the integrated quadratic.
This also covers a zero spectral part. -/
theorem integrated_cs {p n : ℝ} (a : Spectrum p) (b : Spectrum n)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (pointwise : ∀ u, f u ^ 2 ≤ a.profile u * b.profile u) :
    (∫ u in Set.Ioi 0, f u) ^ 2 ≤ (p / 2) * (n / 2) := by
  have ha := a.profile_integrable
  have hb := b.profile_integrable
  have quad (t u : ℝ) : 0 ≤ (t * t) * a.profile u + (2 * t) * f u + b.profile u := by
    have h := pointwise u
    rcases (a.profile_nonneg u).eq_or_lt with he | ht
    · rw [← he, zero_mul] at h
      have hz : f u = 0 := by nlinarith
      simp [← he, hz, b.profile_nonneg u]
    apply nonneg_of_mul_nonneg_left _ ht
    nlinarith only [sq_nonneg (t * a.profile u + f u), h]
  have hi : IntegrableOn f (Set.Ioi 0) := by
    apply (ha.add hb).mono' hf
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_le]
    change -(a.profile u + b.profile u) ≤ f u ∧ f u ≤ a.profile u + b.profile u
    constructor <;> linarith [quad 1 u, quad (-1) u, a.profile_nonneg u, b.profile_nonneg u]
  have h (t : ℝ) : 0 ≤ p / 2 * (t * t) + (2 * ∫ u in Set.Ioi 0, f u) * t + n / 2 := by
    have hq : 0 ≤ ∫ u in Set.Ioi 0,
        (t * t) * a.profile u + (2 * t) * f u + b.profile u :=
      integral_nonneg (fun u => quad t u)
    have hs : IntegrableOn (fun u => (t * t) * a.profile u + (2 * t) * f u) (Set.Ioi 0) :=
      (ha.const_mul _).add (hi.const_mul _)
    rw [integral_add hs hb,
      integral_add (ha.const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul, a.profile_total, b.profile_total] at hq
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

/-- Two positive spectral measures and a mixed trace integrand. -/
structure Kernel (p n : ℝ) where
  left : Spectrum p
  right : Spectrum n
  mixed : ℝ → ℝ
  measurable : AEStronglyMeasurable mixed (volume.restrict (Set.Ioi 0))
  pointwise : ∀ u, mixed u ^ 2 ≤ left.profile u * right.profile u

theorem factor_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {p n : ℝ} (x y : K) (hx : ‖x‖ ^ 2 ≤ p) (hy : ‖y‖ ^ 2 ≤ n) :
    (inner (𝕜 := ℝ) x y) ^ 2 ≤ p * n := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs, mul_pow] at h
  exact h.trans (mul_le_mul hx hy (sq_nonneg _) ((sq_nonneg _).trans hx))

namespace Kernel
variable {p n : ℝ} (a : Kernel p n)

def ofFactors {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (l : Spectrum p) (r : Spectrum n) (x y : ℝ → K)
    (hx : ∀ u, ‖x u‖ ^ 2 ≤ l.profile u) (hy : ∀ u, ‖y u‖ ^ 2 ≤ r.profile u)
    (hm : AEStronglyMeasurable (fun u => inner (𝕜 := ℝ) (x u) (y u))
      (volume.restrict (Set.Ioi 0))) : Kernel p n where
  left := l
  right := r
  mixed u := inner (𝕜 := ℝ) (x u) (y u)
  measurable := hm
  pointwise u := factor_bound _ _ (hx u) (hy u)

def integral : ℝ := ∫ u in Set.Ioi 0, a.mixed u

def block : Block where
  p := p
  n := n
  c := a.integral
  pos := by rw [← a.left.moment]; exact integral_nonneg (fun _ => abs_nonneg _)
  neg := by rw [← a.right.moment]; exact integral_nonneg (fun _ => abs_nonneg _)
  cs := integrated_cs a.left a.right a.measurable a.pointwise

end Kernel

section Model

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pairing (J : B →ₗ[ℝ] H) (x y : B) : ℝ := inner (𝕜 := ℝ) (J x) (J y)

/-- The bounded-density inputs: sign duality, spectral parts, inverse
functional calculus, and the paired divided-difference derivative.
The mixed kernels correspond to the two signs of the direction. -/
structure Model (J : B →ₗ[ℝ] H) (S : B → B) where
  part : B → B
  split : ∀ x, part x - part (-x) = x
  square : B → B
  inverse : ∀ x, square (S x) = x
  test : B → B →ₗ[ℝ] ℝ
  contractive : ∀ d x, test d x ≤ ‖x‖
  plus : ∀ d z, Kernel (pairing J (part d) (part z)) (pairing J (part d) (part (-z)))
  minus : ∀ d z, Kernel (pairing J (part (-d)) (part z)) (pairing J (part (-d)) (part (-z)))
  derivative : ∀ (v d : B) (t : ℝ), let z := v + t • d
    HasDerivAt (fun u : ℝ => test d (square (v + u • d)))
      (2 * pairing J (part d + part (-d)) (part z + part (-z)) -
        4 * ((plus d z).integral - (minus d z).integral)) t

namespace Model
variable {J : B →ₗ[ℝ] H} {S : B → B} (a : Model J S)

def path (x y : B) : TracePath (‖J (S x) - J (S y)‖ ^ 2) ‖x - y‖ where
  test t := a.test (S x - S y) (a.square (S y + t • (S x - S y)))
  intercept := pairing J (S x - S y) (S y)
  endpoint := by
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel, a.inverse]
    simpa only [map_sub] using a.contractive (S x - S y) (x - y)
  split t := by
    let d := S x - S y
    let z := S y + t • d
    let b := a.plus d z
    let c := a.minus d z
    let negBlock : Block :=
      { c.block with c := -c.integral, cs := by rw [neg_sq]; exact c.block.cs }
    refine ⟨b.block, negBlock, ?_, ?_⟩
    · change pairing J (a.part d) (a.part z) - pairing J (a.part d) (a.part (-z)) -
        (pairing J (a.part (-d)) (a.part z) - pairing J (a.part (-d)) (a.part (-z))) =
        pairing J d (S y) + t * ‖J (S x) - J (S y)‖ ^ 2
      unfold pairing
      rw [← inner_sub_right, ← inner_sub_right, ← inner_sub_left, ← map_sub,
        ← map_sub, a.split, a.split]
      unfold z
      rw [map_add, map_smul, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [d, map_sub]
    · have hd := a.derivative (S y) d t
      dsimp only at hd
      convert hd using 1
      change 2 * (pairing J (a.part d) (a.part z) + pairing J (a.part d) (a.part (-z))) -
          4 * b.integral + (2 * (pairing J (a.part (-d)) (a.part z) +
          pairing J (a.part (-d)) (a.part (-z))) - 4 * -c.integral) =
        2 * pairing J (a.part d + a.part (-d)) (a.part z + a.part (-z)) -
          4 * (b.integral - c.integral)
      simp only [pairing, map_add, inner_add_left, inner_add_right]
      ring

include a in
theorem modulus (x y : B) :
    ‖J (S x) - J (S y)‖ ^ 2 ≤ coefficient * ‖x - y‖ :=
  (a.path x y).estimate

end Model
end Model

section Diagonal

def scalar (x : ℝ) := if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x)

theorem scalar_inverse (x : ℝ) : scalar x * |scalar x| = x := by
  unfold scalar
  split
  · rename_i hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← sq, Real.sq_sqrt hx]
  · rename_i hx
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, ← sq,
      Real.sq_sqrt (by linarith : 0 ≤ -x), neg_neg]

theorem scalar_mass (x : ℝ) : scalar x ^ 2 = |x| := by
  simpa [abs_mul, ← sq, sq_abs] using congrArg abs (scalar_inverse x)

theorem inverse_bound {x y : ℝ} (h : y ≤ x) :
    (x - y) ^ 2 ≤ 2 * (x * |x| - y * |y|) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (hy.trans h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hy]
  rw [abs_of_nonpos hy]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    nlinarith [sq_nonneg (x + y)]
  rw [abs_of_nonpos hx]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hx]

theorem scalar_modulus (x y : ℝ) : (scalar x - scalar y) ^ 2 ≤ 2 * |x - y| := by
  rcases le_total (scalar y) (scalar x) with h | h
  · have b := inverse_bound h
    rw [scalar_inverse, scalar_inverse] at b
    linarith [le_abs_self (x - y)]
  · have b := inverse_bound h
    rw [scalar_inverse, scalar_inverse, ← neg_sub, neg_sq] at b
    linarith [neg_le_abs (x - y)]

theorem diagonal_modulus {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * (scalar (x i) - scalar (y i)) ^ 2 ≤ 2 * ∑ i, w i * |x i - y i| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scalar_modulus _ _) (hw i)

theorem scalar_lower {C : ℝ} (h : ∀ x y, (scalar x - scalar y) ^ 2 ≤ C * |x - y|) :
    2 ≤ C := by
  have b := h 1 (-1)
  norm_num [scalar] at b
  linarith

end Diagonal

end EMG.SignedRoot
