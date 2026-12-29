import EffectiveMackeyGleason.SignedRoot
import EffectiveMackeyGleason.DifferentialSpectral

noncomputable section
namespace EMG.Differential
open Matrix Finset MeasureTheory Filter Topology SignedRoot
open scoped Matrix.L2OpNorm
variable {n : ℕ}
set_option maxHeartbeats 1000000

def wave (x u : ℝ) := x * Real.exp (-u * x)

theorem wave_sq {x : ℝ} (hx : 0 ≤ x) (u : ℝ) : wave x u ^ 2 = heat x u := by
  unfold wave heat
  rw [abs_of_nonneg hx, mul_pow, sq (Real.exp _), ← Real.exp_add]
  ring_nf


theorem tau_add (a b : M n) : tau (a+b) = tau a + tau b := by simp [tau, add_div]

theorem tau_comm (a b : M n) : tau (a*b) = tau (b*a) := by
  unfold tau
  rw [trace_mul_comm]

theorem tau_star (a : M n) : tau (star a) = tau a := by
  simp [tau, Matrix.star_eq_conjTranspose, trace_conjTranspose]

theorem tau_pos (a : M n) : 0 ≤ tau (star a * a) := by
  unfold tau Matrix.trace
  rw [Complex.re_sum]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply sum_nonneg
  intro j _
  rw [Matrix.star_eq_conjTranspose, conjTranspose_apply, mul_comm]
  simp [Complex.mul_conj, Complex.normSq_nonneg]

theorem diag_star (x : Fin n → ℝ) : star (diag x) = diag x := by
  simp [diag, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def]

theorem diag_sq (x : Fin n → ℝ) : diag x * diag x = diag (fun i => x i ^ 2) := by
  simp [diag, diagonal_mul_diagonal, sq]

theorem tau_diag (e : M n) (x : Fin n → ℝ) :
    tau (e * diag x) = ∑ i, (e i i).re / (n : ℝ) * x i := by
  unfold tau Matrix.trace
  simp [diag, Complex.re_sum, mul_diagonal, sum_div, div_mul_eq_mul_div]

theorem entry_pos (w : M n) (i : Fin n) : 0 ≤ ((w * star w) i i).re := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply sum_nonneg
  intro j _
  simp [Matrix.star_eq_conjTranspose, Complex.mul_conj, Complex.normSq_nonneg]

def atomic (w x : Fin n → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

theorem atomic_int (w x : Fin n → ℝ) (f : ℝ → ℝ) :
    Integrable f (atomic w x) := by
  apply integrable_finset_sum_measure.mpr
  intro i _
  exact integrable_dirac.smul_measure ENNReal.ofReal_ne_top

theorem atomic_eval (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
    (∫ r, f r ∂atomic w x) = ∑ i, w i * f (x i) := by
  unfold atomic
  rw [integral_finset_sum_measure]
  · simp [integral_smul_measure, ENNReal.toReal_ofReal, hw]
  · exact integrable_finset_sum_measure.mp (atomic_int w x f)

def spec (w : M n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    SignedRoot.Spectrum (tau (w * star w * diag x)) where
  μ := atomic (fun i => ((w * star w) i i).re / (n : ℝ)) x
  finite := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    (atomic_int _ _ (fun _ => 1))
  first := atomic_int _ _ _
  moment := by
    rw [atomic_eval _ _ (fun i => div_nonneg (entry_pos w i) (by positivity)), tau_diag]
    simp [abs_of_nonneg, hx]

def pulse (x : Fin n → ℝ) (u : ℝ) := diag (fun i => wave (x i) u)

theorem profile (w : M n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (u : ℝ) :
    (spec w x hx).profile u = tau (w * star w * (pulse x u * pulse x u)) := by
  unfold SignedRoot.Spectrum.profile spec pulse
  dsimp only
  rw [atomic_eval _ _ (fun i => div_nonneg (entry_pos w i) (by positivity)), diag_sq, tau_diag]
  simp only [wave_sq (hx _)]


theorem trace_cs (a b : M n) :
    tau (star b * a) ^ 2 ≤ tau (star a * a) * tau (star b * b) := by
  have h (r : ℝ) : 0 ≤ tau (star a * a) * (r*r) + (2*tau (star b * a))*r +
      tau (star b * b) := by
    have e := tau_pos (r • a + b)
    have hs : tau (star a * b) = tau (star b * a) := by
      rw [← tau_star (star a * b), Matrix.star_mul, star_star]
    simp only [star_add, star_smul, star_trivial, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, tau_add, tau_smul, hs] at e
    linarith
  have p := discrim_le_zero h
  unfold discrim at p
  linarith

theorem mixed_cs (w k a b : M n) (hk : star k * k = 1) (ha : star a = a)
    (hb : star b = b) :
    tau (k * a * (w * star w) * b) ^ 2 ≤
      tau (w * star w * (a*a)) * tau (w * star w * (b*b)) := by
  have e := trace_cs (k*a*w) (b*w)
  have eq (c : M n) : tau (star w * (c * (c*w))) = tau (w * star w * (c*c)) := by
    rw [← Matrix.mul_assoc c c, ← Matrix.mul_assoc, tau_comm _ w]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.star_mul, ha, hb, Matrix.mul_assoc] at e
  rw [← Matrix.mul_assoc (star k) k, hk, Matrix.one_mul, eq, eq] at e
  have h : tau (star w * (b * (k * (a * w)))) = tau (k * a * (w * star w) * b) := by
    rw [← Matrix.mul_assoc, tau_comm]
    simp only [Matrix.mul_assoc]
  rwa [h] at e

def kernel (w k : M n) (hk : star k * k = 1) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    Kernel (tau (w * star w * diag x)) (tau (w * star w * diag y)) where
  left := spec w x hx
  right := spec w y hy
  mixed u := tau (k * pulse x u * (w * star w) * pulse y u)
  measurable := by
    have c (z : Fin n → ℝ) : Continuous (pulse z) := by
      unfold pulse diag
      apply Continuous.matrix_diagonal
      apply continuous_pi
      intro i
      unfold wave
      fun_prop
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_re.comp
      (((continuous_const.mul (c x)).mul continuous_const).mul (c y)).matrix_trace).div_const _
  pointwise u := by
    rw [profile, profile]
    exact mixed_cs w k _ _ hk (diag_star _) (diag_star _)

end EMG.Differential
