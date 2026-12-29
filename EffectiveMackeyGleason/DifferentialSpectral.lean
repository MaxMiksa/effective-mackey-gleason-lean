import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Spectrum

noncomputable section
namespace EMG.Differential
open Matrix Finset Filter Topology
open scoped Matrix.L2OpNorm

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev U (n : ℕ) := unitary (M n)
variable {n : ℕ}

def rot (u : U n) (a : M n) := star u.val * a * u.val
def diag (x : Fin n → ℝ) : M n := diagonal (fun i => (x i : ℂ))

theorem rot_mul (u : U n) (a b : M n) : rot u (a*b) = rot u a * rot u b := by
  have h : u.val * star u.val = 1 := u.property.2
  unfold rot
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u.val (star u.val), h, Matrix.one_mul]


set_option maxHeartbeats 800000

theorem uu (u : U n) : u.val * star u.val = 1 := u.property.2
theorem su (u : U n) : star u.val * u.val = 1 := u.property.1

def back (u : U n) (a : M n) := u.val * a * star u.val

theorem back_rot (u : U n) (a : M n) : back u (rot u a) = a := by
  unfold back rot
  simp only [Matrix.mul_assoc, uu, Matrix.mul_one]
  rw [← Matrix.mul_assoc, uu, Matrix.one_mul]

theorem rot_back (u : U n) (a : M n) : rot u (back u a) = a := by
  unfold back rot
  simp only [Matrix.mul_assoc, su, Matrix.mul_one]
  rw [← Matrix.mul_assoc, su, Matrix.one_mul]

theorem rot_inj (u : U n) : Function.Injective (rot u) :=
  Function.LeftInverse.injective (back_rot u)

def fc {a : M n} (h : a.IsHermitian) (f : ℝ → ℝ) :=
  back h.eigenvectorUnitary (diag (f ∘ h.eigenvalues))

theorem spectral {a : M n} (h : a.IsHermitian) :
    rot h.eigenvectorUnitary a = diag h.eigenvalues := h.star_mul_self_mul_eq_diagonal

theorem intertwine {x y : Fin n → ℝ} {b : M n} (e : diag x * b = b * diag y)
    (f : ℝ → ℝ) : diag (f ∘ x) * b = b * diag (f ∘ y) := by
  ext i j : 2
  have k := congrArg (fun a : M n => a i j) e
  simp only [diag, diagonal_mul, mul_diagonal, Function.comp_apply] at k ⊢
  by_cases hb : b i j = 0
  · simp [hb]
  rw [mul_comm] at k ⊢
  rw [Complex.ofReal_injective (mul_left_cancel₀ hb k)]

theorem fc_rot {a : M n} (h : a.IsHermitian) (u : U n) {x : Fin n → ℝ}
    (e : rot u a = diag x) (f : ℝ → ℝ) : rot u (fc h f) = diag (f ∘ x) := by
  let v : U n := h.eigenvectorUnitary
  have k : diag x * (star u.val * v.val) = star u.val * v.val * diag h.eigenvalues := by
    rw [← e, ← spectral h]
    change rot u a * _ = _ * rot v a
    unfold rot
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.val (star u.val), uu, Matrix.one_mul,
        ← Matrix.mul_assoc v.val (star v.val), uu, Matrix.one_mul]
  have l := intertwine k f
  change rot u (back v _) = _
  unfold rot back
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star u.val) v.val, ← Matrix.mul_assoc _ (diag _) _, ← l]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc v.val (star v.val), uu, Matrix.one_mul, su, Matrix.mul_one]

theorem compactU (n : ℕ) : CompactSpace (U n) := by
  apply isCompact_iff_compactSpace.mp
  haveI : ProperSpace (M n) := FiniteDimensional.proper ℂ _
  apply (isCompact_closedBall (0 : M n) 1).of_isClosed_subset
  · change IsClosed ({x : M n | star x * x = 1} ∩ {x : M n | x * star x = 1})
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    cases subsingleton_or_nontrivial (M n) with
    | inl h => simp [Subsingleton.elim x 0]
    | inr h => exact (CStarRing.norm_coe_unitary (⟨x,hx⟩ : U n)).le

def entries (a : M n) (i : Fin n) := (a i i).re

theorem continuous_fc (a : ℝ → M n) (ha : ∀ t, (a t).IsHermitian)
    (ca : Continuous a) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => fc (ha t) f) := by
  letI := compactU n
  let b : ℝ × U n → M n := fun p => rot p.2 (a p.1)
  let x := fun p => entries (b p)
  have cb : Continuous b := by unfold b rot; fun_prop
  have cx (i : Fin n) : Continuous (fun p => x p i) := by
    exact Complex.continuous_re.comp ((continuous_apply i).comp
      ((continuous_apply i).comp cb))
  rw [continuous_iff_isClosed]
  intro s hs
  let g : ℝ × U n → M n := fun p => back p.2 (diag (f ∘ x p))
  have cg : Continuous g := by
    have cd : Continuous (fun p => diag (f ∘ x p)) :=
      (continuous_pi fun i => Complex.continuous_ofReal.comp (hf.comp (cx i))).matrix_diagonal
    unfold g back
    fun_prop
  have ce : IsClosed {p | b p = diag (x p)} :=
    isClosed_eq cb ((continuous_pi fun i => Complex.continuous_ofReal.comp (cx i)).matrix_diagonal)
  convert isClosedMap_fst_of_compactSpace _ (ce.inter (hs.preimage cg)) using 1
  ext t
  constructor
  · intro ht
    let u : U n := (ha t).eigenvectorUnitary
    have ex : x (t,u) = (ha t).eigenvalues := by
      change entries (rot (ha t).eigenvectorUnitary (a t)) = _
      rw [spectral]
      funext i
      simp [entries, diag]
    refine ⟨(t,u), ⟨?_, ?_⟩, rfl⟩
    · change b (t,u) = diag (x (t,u))
      rw [ex]
      exact spectral _
    · change back u (diag (f ∘ x (t,u))) ∈ s
      rw [ex]
      exact ht
  · rintro ⟨⟨r,u⟩,⟨he,hg⟩,rfl⟩
    change fc (ha r) f ∈ s
    rw [← back_rot u (fc _ _), fc_rot (ha r) u (x := x (r,u)) he]
    exact hg


theorem rot_sub (u : U n) (a b : M n) : rot u (a-b) = rot u a - rot u b := by
  simp [rot, Matrix.mul_sub, Matrix.sub_mul]

theorem rot_smul (u : U n) (r : ℝ) (a : M n) : rot u (r • a) = r • rot u a := by
  simp [rot, Matrix.mul_smul, Matrix.smul_mul]

theorem rot_one (u : U n) : rot u 1 = 1 := by simp [rot, su]

theorem fc_basic {a : M n} (h : a.IsHermitian) (f : ℝ → ℝ) :
    rot h.eigenvectorUnitary (fc h f) = diag (f ∘ h.eigenvalues) := rot_back _ _

theorem fc_diff {a : M n} (h : a.IsHermitian) (f : ℝ → ℝ) (r : ℝ) :
    fc h f - f r • (1 : M n) = fc h (dslope f r) * (a - r • (1 : M n)) := by
  apply rot_inj h.eigenvectorUnitary
  rw [rot_sub, rot_mul, rot_sub, rot_smul, rot_smul, rot_one, spectral, fc_basic, fc_basic]
  ext i j : 2
  by_cases e : i = j
  · subst j
    have k := sub_smul_dslope f r (h.eigenvalues i)
    simp only [smul_eq_mul] at k
    simp [diag, diagonal_mul, Complex.real_smul, mul_comm]
    rw [mul_comm]
    exact_mod_cast k.symm
  · simp [diag, diagonal_mul, diagonal_apply_ne _ e, Matrix.one_apply_ne e]

theorem fc_column {a b : M n} (ha : a.IsHermitian) (hb : b.IsHermitian)
    (f : ℝ → ℝ) (i j : Fin n) :
    let u : U n := ha.eigenvectorUnitary
    rot u (fc hb f - fc ha f) i j =
      rot u (fc hb (dslope f (ha.eigenvalues j)) * (b-a)) i j := by
  intro u
  let r := ha.eigenvalues j
  let g := fc hb (dslope f r)
  have k : fc hb f - fc ha f = g * (b-a) + (g * (a - r • (1 : M n)) -
      (fc ha f - f r • (1 : M n))) := by
    have e := fc_diff hb f r
    change _ = g * _ at e
    rw [Matrix.mul_sub] at e
    rw [Matrix.mul_sub, Matrix.mul_sub]
    exact sub_eq_iff_eq_add.mpr (by abel_nf; linear_combination (norm := abel) e)
  rw [k]
  have add (x y : M n) : rot u (x+y) = rot u x + rot u y := by
    simp [rot, Matrix.mul_add, Matrix.add_mul]
  rw [add, rot_sub, rot_mul u g (a - _), rot_sub, rot_sub, rot_smul, rot_smul, rot_one,
      show rot u a = diag ha.eigenvalues from spectral ha,
      show rot u (fc ha f) = diag (f ∘ ha.eigenvalues) from fc_basic ha f]
  have z (k : Fin n) : (diag ha.eigenvalues - r • (1 : M n)) k j = 0 := by
    by_cases e : k = j <;> simp [diag, r, diagonal_apply, Matrix.one_apply, e, Complex.real_smul]
  have w : (diag (f ∘ ha.eigenvalues) - f r • (1 : M n)) i j = 0 := by
    by_cases e : i = j <;> simp [diag, r, diagonal_apply, Matrix.one_apply, e, Complex.real_smul]
  simp only [Matrix.add_apply, Matrix.sub_apply (rot u g * _), w, Matrix.mul_apply, z,
    mul_zero, sum_const_zero, sub_zero, add_zero]
  rfl


def tau (a : M n) := a.trace.re / (n : ℝ)

theorem tau_rot (u : U n) (a : M n) : tau (rot u a) = tau a := by
  unfold tau rot
  rw [trace_mul_cycle, uu, Matrix.one_mul]

theorem tau_smul (r : ℝ) (a : M n) : tau (r • a) = r * tau a := by
  simp [tau, Complex.smul_re, mul_div_assoc]

theorem tau_sub (a b : M n) : tau (a-b) = tau a - tau b := by
  simp [tau, sub_div]

def diff (x : Fin n → ℝ) (f : ℝ → ℝ) (d : M n) : M n :=
  of fun i j => (dslope f (x j) (x i)) • d i j

theorem trace_derivative (a : ℝ → M n) (ha : ∀ t, (a t).IsHermitian)
    (ca : Continuous a) (d k : M n) (t : ℝ)
    (hd : ∀ s, a s - a t = (s-t) • d) (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    let u : U n := (ha t).eigenvectorUnitary
    HasDerivAt (fun s => tau (k * fc (ha s) f))
      (tau (rot u k * diff (ha t).eigenvalues f (rot u d))) t := by
  intro u
  let x := (ha t).eigenvalues
  let b : ℝ → M n := fun s => of fun i j =>
    rot u (fc (ha s) (dslope f (x j)) * d) i j
  have cb : Continuous b := by
    apply continuous_matrix
    intro i j
    have hc : Continuous (dslope f (x j)) := by
      rw [continuous_iff_continuousAt]
      intro r
      by_cases e : r = x j
      · subst r; exact continuousAt_dslope_same.mpr (hf _)
      exact (continuousAt_dslope_of_ne e).mpr (hf.continuous.continuousAt)
    have cc := continuous_fc a ha ca hc
    exact (((continuous_const.mul (cc.mul continuous_const)).mul continuous_const).matrix_elem i j)
  have bt : b t = diff x f (rot u d) := by
    ext i j : 2
    change rot (ha t).eigenvectorUnitary (fc (ha t) _ * d) i j = _
    rw [rot_mul, fc_basic]
    simp [diff, diag, diagonal_mul, Complex.real_smul, x, u]
  have eq (s : ℝ) : rot u (fc (ha s) f - fc (ha t) f) = (s-t) • b s := by
    ext i j : 2
    change rot (ha t).eigenvectorUnitary _ i j = _
    rw [fc_column (ha t) (ha s), hd, Matrix.mul_smul, rot_smul]
    rfl
  have c : Continuous (fun s => tau (rot u k * b s)) :=
    (Complex.continuous_re.comp (continuous_const.mul cb).matrix_trace).div_const _
  rw [hasDerivAt_iff_tendsto_slope, ← show x = (ha t).eigenvalues from rfl, ← bt]
  refine ((c.continuousAt (x := t)).continuousWithinAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : s ≠ t := hs
  rw [slope_def_field, ← tau_sub, ← Matrix.mul_sub, ← tau_rot u (k * _), rot_mul u k, eq,
      Matrix.mul_smul, tau_smul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)]
end EMG.Differential
