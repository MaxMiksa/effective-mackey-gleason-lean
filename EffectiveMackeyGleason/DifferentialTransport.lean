import EffectiveMackeyGleason.DifferentialMixed

noncomputable section
namespace EMG.Differential
open Matrix Finset MeasureTheory Filter Topology SignedRoot
open scoped Matrix.L2OpNorm
variable {n : ℕ}
set_option maxHeartbeats 1000000


def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem rot_add (u : U n) (a b : M n) : rot u (a+b) = rot u a + rot u b := by
  simp [rot, Matrix.mul_add, Matrix.add_mul]

theorem rot_star (u : U n) (a : M n) : rot u (star a) = star (rot u a) := by
  simp [rot, Matrix.star_mul, Matrix.mul_assoc]

theorem fc_star {d : M n} (hd : d.IsHermitian) (f : ℝ → ℝ) :
    star (fc hd f) = fc hd f := by
  apply rot_inj hd.eigenvectorUnitary
  rw [rot_star, fc_basic, diag_star]

theorem fc_product {d : M n} (hd : d.IsHermitian) (f g : ℝ → ℝ) :
    fc hd f * fc hd g = fc hd (fun x => f x * g x) := by
  apply rot_inj hd.eigenvectorUnitary
  rw [rot_mul, fc_basic, fc_basic, fc_basic]
  simp [diag, diagonal_mul_diagonal, Function.comp_def]

theorem fc_self {d : M n} (hd : d.IsHermitian) : fc hd id = d := by
  apply rot_inj hd.eigenvectorUnitary
  rw [spectral, fc_basic, Function.id_comp]

theorem fc_sum {d : M n} (hd : d.IsHermitian) :
    fc hd pos + fc hd neg = fc hd abs := by
  apply rot_inj hd.eigenvectorUnitary
  rw [rot_add, fc_basic, fc_basic, fc_basic]
  ext i j : 2
  by_cases e : i = j
  · subst j
    simp [diag, ← Complex.ofReal_add, parts_add]
  simp [diag, diagonal_apply_ne _ e]

theorem fc_split {d : M n} (hd : d.IsHermitian) :
    fc hd pos - fc hd neg = d := by
  apply rot_inj hd.eigenvectorUnitary
  rw [rot_sub, fc_basic, fc_basic, spectral]
  ext i j : 2
  by_cases e : i = j
  · subst j
    simp [diag, ← Complex.ofReal_sub, parts_sub]
  simp [diag, diagonal_apply_ne _ e]

theorem sgn_prod {d : M n} (hd : d.IsHermitian) :
    fc hd sgn * d = fc hd abs := by
  calc
    _ = fc hd sgn * fc hd id := by rw [fc_self]
    _ = fc hd abs := by
      rw [fc_product]
      apply congrArg (fc hd)
      funext x
      unfold sgn
      split
      · rename_i h; simp [abs_of_nonneg h]
      · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]

theorem sgn_comm {d : M n} (hd : d.IsHermitian) :
    d * fc hd sgn = fc hd sgn * d := by
  have h := congrArg star (sgn_prod hd)
  rw [Matrix.star_mul, fc_star, fc_star, show star d = d from hd] at h
  exact h.trans (sgn_prod hd).symm

theorem sgn_unit {d : M n} (hd : d.IsHermitian) :
    star (fc hd sgn) * fc hd sgn = 1 := by
  rw [fc_star]
  apply rot_inj hd.eigenvectorUnitary
  rw [rot_mul, fc_basic, diag_sq, rot_one]
  ext i j : 2
  by_cases e : i = j
  · subst j
    simp [diag, sgn]
  simp [diag, diagonal_apply_ne _ e, Matrix.one_apply_ne e]

theorem rotated_unit {d : M n} (hd : d.IsHermitian) (u : U n) :
    star (rot u (fc hd sgn)) * rot u (fc hd sgn) = 1 := by
  rw [← rot_star, ← rot_mul, sgn_unit, rot_one]

def factor {d : M n} (hd : d.IsHermitian) (f : ℝ → ℝ) (u : U n) :=
  rot u (fc hd (Real.sqrt ∘ f))

theorem factor_sq {d : M n} (hd : d.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (u : U n) :
    factor hd f u * star (factor hd f u) = rot u (fc hd f) := by
  unfold factor
  rw [← rot_star, fc_star, ← rot_mul, fc_product]
  have e : (fun x => (Real.sqrt ∘ f) x * (Real.sqrt ∘ f) x) = f := by
    funext x
    exact Real.mul_self_sqrt (hf x)
  rw [e]

theorem factor_trace {d z : M n} (hd : d.IsHermitian) (hz : z.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (g : ℝ → ℝ) :
    let w := factor hd f hz.eigenvectorUnitary
    tau (w * star w * diag (g ∘ hz.eigenvalues)) = tau (fc hd f * fc hz g) := by
  dsimp only
  rw [factor_sq hd f hf, ← fc_basic hz g, ← rot_mul, tau_rot]

def reindex {p q r s : ℝ} (k : Kernel p q) (hp : p = r) (hq : q = s) : Kernel r s :=
  hp ▸ hq ▸ k

theorem reindex_value {p q r s : ℝ} (k : Kernel p q) (hp : p = r) (hq : q = s) :
    (reindex k hp hq).integral = k.integral := by
  subst r s
  rfl

def spectralKernel {d z : M n} (hd : d.IsHermitian) (hz : z.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Kernel (tau (fc hd f * fc hz pos)) (tau (fc hd f * fc hz neg)) :=
  reindex (kernel (factor hd f hz.eigenvectorUnitary)
    (rot hz.eigenvectorUnitary (fc hd sgn)) (rotated_unit hd _)
    (pos ∘ hz.eigenvalues) (neg ∘ hz.eigenvalues)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _))
    (factor_trace hd hz f hf pos) (factor_trace hd hz f hf neg)

def plusKernel {d z : M n} (hd : d.IsHermitian) (hz : z.IsHermitian) :=
  spectralKernel hd hz pos (fun _ => le_max_right _ _)

def minusKernel {d z : M n} (hd : d.IsHermitian) (hz : z.IsHermitian) :=
  spectralKernel hd hz neg (fun _ => le_max_right _ _)

theorem spectralKernel_value {d z : M n} (hd : d.IsHermitian) (hz : z.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let u : U n := hz.eigenvectorUnitary
    (spectralKernel hd hz f hf).integral =
      tau (rot u (fc hd sgn) * mix (pos ∘ hz.eigenvalues) (neg ∘ hz.eigenvalues)
        (rot u (fc hd f))) := by
  unfold spectralKernel
  dsimp only
  rw [reindex_value, kernel_value, factor_sq hd f hf]

theorem kernel_difference {d z : M n} (hd : d.IsHermitian) (hz : z.IsHermitian) :
    let u : U n := hz.eigenvectorUnitary
    (plusKernel hd hz).integral - (minusKernel hd hz).integral =
      tau (rot u (fc hd sgn) * mix (pos ∘ hz.eigenvalues) (neg ∘ hz.eigenvalues)
        (rot u d)) := by
  unfold plusKernel minusKernel
  dsimp only
  rw [spectralKernel_value, spectralKernel_value, ← tau_sub, ← Matrix.mul_sub,
    ← mix_sub, ← rot_sub, fc_split]

theorem signed_derivative (a : ℝ → M n) (ha : ∀ t, (a t).IsHermitian)
    (ca : Continuous a) (d : M n) (hd : d.IsHermitian) (t : ℝ)
    (hline : ∀ s, a s - a t = (s-t) • d) :
    HasDerivAt (fun s => tau (fc hd sgn * fc (ha s) (fun x => x * |x|)))
      (2 * tau ((fc hd pos + fc hd neg) * (fc (ha t) pos + fc (ha t) neg)) -
        4 * ((plusKernel hd (ha t)).integral - (minusKernel hd (ha t)).integral)) t := by
  let u : U n := (ha t).eigenvectorUnitary
  have h := trace_derivative a ha ca d (fc hd sgn) t hline _
    (fun x => (square_scalar x).differentiableAt)
  have h₁ : star (rot u d) = rot u d := by rw [← rot_star, show star d = d from hd]
  have h₂ : star (rot u (fc hd sgn)) = rot u (fc hd sgn) := by rw [← rot_star, fc_star]
  have h₃ : rot u d * rot u (fc hd sgn) = rot u (fc hd sgn) * rot u d := by
    rw [← rot_mul, ← rot_mul, sgn_comm]
  convert h using 1
  rw [diff_trace _ _ _ h₁ h₂ h₃, kernel_difference, fc_sum, fc_sum,
    ← rot_mul, sgn_prod, ← fc_basic (ha t) abs, ← rot_mul, tau_rot]

end EMG.Differential
