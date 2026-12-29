import EffectiveMackeyGleason.DifferentialKernel
import EffectiveMackeyGleason.DifferentialPotential

noncomputable section
namespace EMG.Differential
open Matrix Finset MeasureTheory Filter Topology SignedRoot
open scoped Matrix.L2OpNorm
variable {n : ℕ}
set_option maxHeartbeats 1000000


def harmonic (x y : ℝ) := x * y / (x+y)

theorem harmonic_symm (x y : ℝ) : harmonic x y = harmonic y x := by
  unfold harmonic
  rw [mul_comm, add_comm]

theorem wave_integrable {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun u => wave x u * wave y u) (Set.Ioi 0) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, wave, IntegrableOn]
  have e : (fun u => wave x u * wave y u) =
      fun u => (x*y) * Real.exp (-(x+y)*u) := by
    funext u
    unfold wave
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf
  rw [e]
  exact (integrableOn_exp_mul_Ioi (by linarith : -(x+y) < 0) 0).const_mul _

def mix (x y : Fin n → ℝ) (e : M n) : M n :=
  of fun i j => harmonic (x i) (y j) • e i j

theorem mix_sub (x y : Fin n → ℝ) (e f : M n) :
    mix x y (e-f) = mix x y e - mix x y f := by
  ext i j : 2
  simp [mix, smul_sub]

theorem mix_star (x y : Fin n → ℝ) (e : M n) :
    star (mix x y e) = mix y x (star e) := by
  ext i j : 2
  simp [Matrix.star_eq_conjTranspose, mix, harmonic_symm (x j) (y i)]

theorem mix_trace (x y : Fin n → ℝ) (k e : M n) :
    tau (k * mix x y e) =
      ∑ i, ∑ j, ((k i j * e j i).re / (n : ℝ)) * harmonic (x j) (y i) := by
  unfold tau Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, sum_div, mix, of_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_smul_comm, Complex.smul_re, smul_eq_mul]
  ring

theorem pulse_trace (x y : Fin n → ℝ) (k e : M n) (u : ℝ) :
    tau (k * pulse x u * e * pulse y u) =
      ∑ i, ∑ j, ((k i j * e j i).re / (n : ℝ)) * (wave (x j) u * wave (y i) u) := by
  unfold tau Matrix.trace pulse diag
  simp only [Matrix.diag_apply, mul_diagonal]
  rw [Complex.re_sum, sum_div]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum, sum_div]
  simp only [mul_diagonal]
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem mixed_total (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (k e : M n) :
    (∫ u in Set.Ioi 0, tau (k * pulse x u * e * pulse y u)) = tau (k * mix x y e) := by
  simp_rw [pulse_trace]
  rw [mix_trace, integral_finset_sum]
  · apply sum_congr rfl
    intro i _
    rw [integral_finset_sum]
    · apply sum_congr rfl
      intro j _
      rw [integral_const_mul, show (∫ u in Set.Ioi 0, wave (x j) u * wave (y i) u) =
        harmonic (x j) (y i) from mixed_kernel (hx j) (hy i)]
    · intro j _
      exact (wave_integrable (hx j) (hy i)).const_mul _
  · intro i _
    apply integrable_finset_sum
    intro j _
    exact (wave_integrable (hx j) (hy i)).const_mul _

theorem kernel_value (w k : M n) (hk : star k * k = 1) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (kernel w k hk x y hx hy).integral = tau (k * mix x y (w * star w)) :=
  mixed_total x y hx hy k _

def pos (x : ℝ) := max x 0
def neg (x : ℝ) := max (-x) 0

theorem parts_add (x : ℝ) : pos x + neg x = |x| := by
  unfold pos neg
  rcases le_total 0 x with h|h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
  rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]

theorem parts_sub (x : ℝ) : pos x - neg x = x := by
  unfold pos neg
  rcases le_total 0 x with h|h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

theorem slope_formula (x y : ℝ) :
    dslope (fun r : ℝ => r * |r|) y x = |x| + |y| -
      2 * (harmonic (pos x) (neg y) + harmonic (neg x) (pos y)) := by
  by_cases e : x = y
  · subst y
    rw [dslope_same, (square_scalar x).deriv]
    rcases le_total 0 x with h|h
    · simp [pos, neg, max_eq_right (neg_nonpos.mpr h), harmonic]; ring
    · simp [pos, neg, max_eq_right h, harmonic]; ring
  rw [dslope_of_ne _ e, slope_def_field]
  have hn := sub_ne_zero.mpr e
  unfold pos neg harmonic
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · simp [abs_of_nonneg hx, abs_of_nonneg hy, max_eq_left hx, max_eq_left hy,
      max_eq_right (neg_nonpos.mpr hx), max_eq_right (neg_nonpos.mpr hy)]
    field_simp [hn]
    ring
  · simp [abs_of_nonneg hx, abs_of_nonpos hy, max_eq_left hx, max_eq_right hy,
      max_eq_right (neg_nonpos.mpr hx), max_eq_left (neg_nonneg.mpr hy), ← sub_eq_add_neg]
    field_simp [hn]
    ring
  · simp [abs_of_nonpos hx, abs_of_nonneg hy, max_eq_right hx, max_eq_left hy,
      max_eq_left (neg_nonneg.mpr hx), max_eq_right (neg_nonpos.mpr hy)]
    rw [show -x + y = -(x-y) by ring, div_neg]
    field_simp [hn]
    ring
  · simp [abs_of_nonpos hx, abs_of_nonpos hy, max_eq_right hx, max_eq_right hy]
    field_simp [hn]
    ring

theorem diff_formula (x : Fin n → ℝ) (d : M n) :
    diff x (fun r => r * |r|) d =
      (diag (abs ∘ x) * d + d * diag (abs ∘ x)) -
        (2 : ℝ) • (mix (pos ∘ x) (neg ∘ x) d + mix (neg ∘ x) (pos ∘ x) d) := by
  ext i j : 2
  simp only [diff, of_apply, slope_formula, Matrix.sub_apply, Matrix.add_apply,
    diag, diagonal_mul, mul_diagonal, Matrix.smul_apply, mix, Function.comp_apply,
    Complex.real_smul]
  push_cast
  ring

theorem diff_trace (x : Fin n → ℝ) (d k : M n) (hd : star d = d) (hk : star k = k)
    (hc : d * k = k * d) :
    tau (k * diff x (fun r => r * |r|) d) =
      2 * tau (k * d * diag (abs ∘ x)) - 4 * tau (k * mix (pos ∘ x) (neg ∘ x) d) := by
  have e : tau (k * (diag (abs ∘ x) * d)) = tau (k * d * diag (abs ∘ x)) := by
    rw [← Matrix.mul_assoc, tau_comm _ d, ← Matrix.mul_assoc, hc]
  have m : tau (k * mix (neg ∘ x) (pos ∘ x) d) =
      tau (k * mix (pos ∘ x) (neg ∘ x) d) := by
    rw [← tau_star (k * mix (neg ∘ x) _ _), Matrix.star_mul, mix_star, hd, hk, tau_comm]
  rw [diff_formula, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_add,
    tau_sub, tau_add, tau_smul, tau_add, m, e, ← Matrix.mul_assoc k d]
  ring

end EMG.Differential
