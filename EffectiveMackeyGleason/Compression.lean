import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
namespace EMG.Compression
open Finset

def rho : ℝ := 1 / 2^224
def gamma : ℝ := 1 / 2^24
def lam : ℝ := 1 / 2^88
def grid : ℝ := 2^256
def depth : ℕ := 2^40
def remCost (k : ℕ) : ℝ := 8 * ((k : ℝ) + 1) / grid
def h (r : ℝ) : ℝ := Real.sqrt (r * (1-r))

theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem h_nonneg (r : ℝ) : 0 ≤ h r := Real.sqrt_nonneg _
theorem h_sq {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : h r ^ 2 = r*(1-r) :=
  Real.sq_sqrt (mul_nonneg hr (sub_nonneg.mpr hr'))

theorem h_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : h r ≤ 1/2 := by
  nlinarith [h_sq hr hr', sq_nonneg (r - 1/2)]

theorem centered_trace {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    min r (1-r) ≤ h r := by
  rcases le_total r (1-r) with a | a
  · rw [min_eq_left a]
    nlinarith [h_sq hr hr', h_nonneg r, mul_le_mul_of_nonneg_left a hr]
  · rw [min_eq_right a]
    nlinarith [h_sq hr hr', h_nonneg r, mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hr')]



/-- Algebraic replacement for the second-derivative estimate. No division at endpoints. -/
theorem tangent {r R : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hR : 0 ≤ R) (hR' : R ≤ 1) (hs : R ≤ 3*r) (ht : 1-R ≤ 3*(1-r)) :
    0 ≤ r*(1-R)+R*(1-r)-2*h r*h R ∧
    (R-r)^2 ≤ 12*h r^2*(r*(1-R)+R*(1-r)-2*h r*h R) := by
  let a := r*(1-R)+R*(1-r)
  let c := 2*h r*h R
  have ha : 0 ≤ a := add_nonneg (mul_nonneg hr (sub_nonneg.mpr hR'))
    (mul_nonneg hR (sub_nonneg.mpr hr'))
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (h_nonneg r)) (h_nonneg R)
  have id : a^2-c^2 = (R-r)^2 := by
    unfold a c
    rw [mul_pow, mul_pow, h_sq hr hr', h_sq hR hR']
    ring
  have ca : c ≤ a := by nlinarith [sq_nonneg (R-r)]
  have upper : a ≤ 6*h r^2 := by
    unfold a
    rw [h_sq hr hr']
    nlinarith only [mul_le_mul_of_nonneg_left ht hr,
      mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hr')]
  refine ⟨sub_nonneg.mpr ca, ?_⟩
  change (R-r)^2 ≤ 12*h r^2*(a-c)
  nlinarith only [id, mul_le_mul_of_nonneg_right (show a+c ≤ 12*h r^2 by linarith)
    (sub_nonneg.mpr ca)]

/-- Positivity on affine combinations of the five observables used below.
R is the child trace; t is the threshold. This avoids requiring an integral
defined on arbitrary, possibly unbounded functions. -/
def MomentLaw (r d V M : ℝ) : Prop :=
  ∀ a b c e f : ℝ, (∀ R t : ℝ, 0 ≤ R → R ≤ 1 → R ≤ 3*r → 1-R ≤ 3*(1-r) →
    0 ≤ t → t ≤ 1 →
    0 ≤ a+b*R+c*((1-2*t)*(R-r))+e*(R-r)^2+f*h R) →
    0 ≤ a+b*r+c*(2*d)+e*V+f*M

theorem variance {r d V M : ℝ} (law : MomentLaw r d V M) : 4*d^2 ≤ V := by
  have q := law (4*d^2) 0 (-4*d) 1 0 (by
    intro R t _ _ _ _ ht ht'
    nlinarith only [sq_nonneg (R-r-2*d*(1-2*t)),
      mul_nonneg (sq_nonneg d) (mul_nonneg ht (sub_nonneg.mpr ht'))])
  linarith

theorem integrated_tangent {r d V M : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (law : MomentLaw r d V M) :
    M ≤ h r ∧ V ≤ 24*h r^3*(h r-M) := by
  have j := law r (1-2*r) 0 0 (-2*h r) (by
    intro R t hR hR' hs ht _ _
    linarith only [(tangent hr hr' hR hR' hs ht).1])
  have k := law (12*h r^2*r) (12*h r^2*(1-2*r)) 0 (-1) (-24*h r^3) (by
    intro R t hR hR' hs ht _ _
    linarith only [(tangent hr hr' hR hR' hs ht).2])
  constructor
  · rcases (h_nonneg r).eq_or_lt with z | p
    · have m := law 0 0 0 0 (-1) (by
        intro R t hR hR' hs ht _ _
        have q := mul_le_mul hs ht (sub_nonneg.mpr hR') (by linarith : 0 ≤ 3*r)
        nlinarith [h_sq hr hr', h_sq hR hR'])
      linarith
    · apply le_of_mul_le_mul_left _ p
      nlinarith [h_sq hr hr']
  · linarith only [k, congrArg (fun x : ℝ => 24*h r^2*x) (h_sq hr hr')]

/-- Young's inequality in place of weighted Cauchy-Schwarz: linear in d,
so it sums over the whole table without dividing by H. -/
theorem energy_loss {r d V M : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (law : MomentLaw r d V M) :
    d / (h r + rho) ≤ h r / 256 + 384*(h r-M) := by
  obtain ⟨j,k⟩ := integrated_tangent hr hr' law
  have hn := h_nonneg r
  have hp := rho_pos
  have q : d^2 ≤ (h r+rho)^2 * (6*h r*(h r-M)) := by
    have s := mul_le_mul_of_nonneg_right
      (show h r^2 ≤ (h r+rho)^2 by nlinarith)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hn) (sub_nonneg.mpr j))
    linarith only [s,k,variance law]
  rw [div_le_iff₀ (by linarith : 0 < h r+rho)]
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (by linarith))
  linarith only [q, sq_nonneg ((h r+rho)*(h r/256-384*(h r-M)))]



variable {ι : Type*} {s : Finset ι} {w r d V M D : ι → ℝ}

theorem root_entropy (hw : ∀ i ∈ s, 0 ≤ w i) (W : ∑ i ∈ s, w i ≤ 8)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) : ∑ i ∈ s, w i*h (r i) ≤ 4 := by
  have q := sum_le_sum (s := s) fun i hi =>
    mul_le_mul_of_nonneg_left (h_half (hr i hi).1 (hr i hi).2) (hw i hi)
  rw [← sum_mul] at q
  linarith

theorem regularization (hw : ∀ i ∈ s, 0 ≤ w i) (W : ∑ i ∈ s, w i ≤ 8)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) :
    (∑ i ∈ s, w i*h (r i)) - 8*rho ≤
      ∑ i ∈ s, w i / (h (r i)+rho) * (r i*(1-r i)) := by
  have hp := rho_pos
  have q : ∑ i ∈ s, (w i*h (r i)-w i*rho) ≤
      ∑ i ∈ s, w i / (h (r i)+rho) * (r i*(1-r i)) := by
    apply sum_le_sum
    intro i hi
    rw [← h_sq (hr i hi).1 (hr i hi).2, div_mul_eq_mul_div,
      le_div_iff₀ (add_pos_of_nonneg_of_pos (h_nonneg _) hp)]
    linarith only [mul_nonneg (hw i hi) (sq_nonneg rho)]
  rw [sum_sub_distrib, ← sum_mul] at q
  linarith [mul_le_mul_of_nonneg_right W hp.le]

/-- Final scalar step of (11), after the unitary, grid and balanced-cut
comparisons. C is the largest balanced energy among the candidates. -/
theorem common_cut {H S U P C : ℝ} (big : 64*rho ≤ H)
    (reg : H-8*rho ≤ S) (avg : 2*(S-8*rho) ≤ U)
    (mesh : U ≤ 16*P+rho) (balance : P ≤ 4*C) :
    (H-16*rho)/64 ≤ C := by linarith [rho_pos]

/-- Scalar (10) on a center character. D is the discretized child
average for each row; mesh is the one-sided quadrature estimate. -/
theorem compression (hw : ∀ i ∈ s, 0 ≤ w i) (W : ∑ i ∈ s, w i ≤ 8)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1)
    (law : ∀ i ∈ s, MomentLaw (r i) (d i) (V i) (M i))
    (mesh : ∀ i ∈ s, D i ≤ M i + 1/grid)
    (cut : 64*rho ≤ ∑ i ∈ s, w i*h (r i) →
      ((∑ i ∈ s, w i*h (r i))-16*rho)/64 ≤
        ∑ i ∈ s, w i/(h (r i)+rho)*d i) :
    ∑ i ∈ s, w i*D i ≤
      (1-gamma)*(∑ i ∈ s, w i*h (r i)) + 64*rho + 8/grid := by
  have pg : 0 < grid := by unfold grid; norm_num
  have err : ∑ i ∈ s, w i*D i ≤ (∑ i ∈ s, w i*M i)+8/grid := by
    have q := sum_le_sum (s := s) fun i hi =>
      mul_le_mul_of_nonneg_left (mesh i hi) (hw i hi)
    simp only [mul_add, sum_add_distrib, ← sum_mul] at q
    refine q.trans (add_le_add le_rfl ?_)
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right W pg.le
  rcases le_total (64*rho) (∑ i ∈ s, w i*h (r i)) with big | small
  · have e : ∑ i ∈ s, w i/(h (r i)+rho)*d i ≤
        ∑ i ∈ s, ((1/256)*(w i*h (r i))+384*(w i*h (r i)-w i*M i)) := by
      apply sum_le_sum
      intro i hi
      have q := mul_le_mul_of_nonneg_left
        (energy_loss (hr i hi).1 (hr i hi).2 (law i hi)) (hw i hi)
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at e
    unfold gamma
    linarith only [err,e,cut big,big,rho_pos]
  · have j := sum_le_sum (s := s) fun i hi => mul_le_mul_of_nonneg_left
      (integrated_tangent (hr i hi).1 (hr i hi).2 (law i hi)).1 (hw i hi)
    unfold gamma
    linarith only [err,j,small,rho_pos]

theorem gamma_bounds : 0 < gamma ∧ gamma ≤ 1 := by unfold gamma; norm_num

theorem recurrence {X : ℕ → ℝ} {n : ℕ} (base : X 0 ≤ 4)
    (step : ∀ k < n, X (k+1) ≤ (1-gamma)*X k + (64*rho+8/grid)) :
    X n ≤ 4*(1-gamma)^n + (64*rho+8/grid)/gamma := by
  have gp := gamma_bounds.1
  induction n with
  | zero =>
    have q : 0 ≤ (64*rho+8/grid)/gamma := by unfold rho grid; positivity
    simp only [pow_zero, mul_one]
    linarith
  | succ n ih =>
    have q := mul_le_mul_of_nonneg_left (ih fun k hk => step k (by omega))
      (sub_nonneg.mpr gamma_bounds.2)
    rw [pow_succ]
    linarith only [q, step n (by omega), mul_div_cancel₀ (64*rho+8/grid) gp.ne']

theorem reciprocal_block {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : x*y ≤ 1) (n : ℕ) (a : 2 ≤ y^n) : x^n ≤ 1/2 := by
  have z := mul_le_mul_of_nonneg_left a (pow_nonneg hx n)
  rw [← mul_pow] at z
  have q := pow_le_pow_left₀ (mul_nonneg hx hy) p n
  rw [one_pow] at q
  linarith only [z,q]

theorem geometric_decay : (1-gamma)^depth ≤ (1/2:ℝ)^256 := by
  have gn := sub_nonneg.mpr gamma_bounds.2
  have gp := gamma_bounds.1
  have a : 2 ≤ (1+gamma)^(2^24 : ℕ) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ gamma) (2^24))
    unfold gamma
    norm_num
  have q : (1-gamma)^(2^24 : ℕ) ≤ 1/2 := by
    exact reciprocal_block gn (by linarith only [gp]) (by nlinarith only [sq_nonneg gamma]) _ a
  calc
    _ ≤ (1-gamma)^((2^24 : ℕ)*256) :=
      pow_le_pow_of_le_one gn (by linarith only [gp]) (by unfold depth; norm_num)
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg gn _) q _

theorem tree_loss {X : ℕ → ℝ} (base : X 0 ≤ 4)
    (step : ∀ k < depth, X (k+1) ≤ (1-gamma)*X k + (64*rho+8/grid)) :
    X depth < 1/2^192 := by
  refine lt_of_le_of_lt (recurrence base step) ?_
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left geometric_decay (by norm_num : (0:ℝ) ≤ 4)) le_rfl) ?_
  unfold gamma rho grid
  norm_num



def internal (b l : ℝ) : ℝ := 2*l + 2*b*(l+8/grid)
def leaf (b ratio : ℝ) : ℝ :=
  b*(64*(1/2^192+remCost depth)/lam + 288*ratio + 432*lam*(1+ratio))

theorem rem_step (k : ℕ) : remCost (k+1) = remCost k + 8/grid := by
  unfold remCost
  push_cast
  ring

theorem rem_bounds (k : ℕ) (hk : k ≤ depth) :
    0 ≤ remCost k ∧ remCost k ≤ remCost depth ∧ remCost depth ≤ 1 := by
  unfold remCost grid depth
  refine ⟨by positivity, ?_, by norm_num⟩
  have h : (k : ℝ) ≤ (2:ℝ)^40 := by unfold depth at hk; exact_mod_cast hk
  gcongr
  exact hk

theorem internal_budget {b : ℝ} (hb : b ≤ 2^49) :
    24/grid + 16*depth*internal b (remCost depth) < 1/2^90 := by
  unfold internal remCost depth grid
  push_cast
  linarith only [hb]

theorem leaf_budget {b ratio : ℝ} (hb : b ≤ 2^49) (bn : 0 ≤ b)
    (small : ratio ≤ 1/2^256) : leaf b ratio < 1/2^24 := by
  unfold leaf remCost depth grid lam
  push_cast
  linarith only [hb, mul_le_mul_of_nonneg_left small bn]

theorem layer_contraction {a H C : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (mass : ∑ i ∈ s, a i ≤ 1)
    (localBound : ∀ i ∈ s, C i ≤ (1-gamma)*H i + 64*rho + 8/grid) :
    ∑ i ∈ s, a i*C i ≤ (1-gamma)*(∑ i ∈ s, a i*H i) + (64*rho+8/grid) := by
  have q : ∑ i ∈ s, a i*C i ≤
      ∑ i ∈ s, ((1-gamma)*(a i*H i) + a i*(64*rho+8/grid)) := by
    apply sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (localBound i hi) (ha i hi)]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at q
  have hp : 0 ≤ 64*rho+8/grid := by unfold rho grid; positivity
  linarith only [q, mul_le_mul_of_nonneg_right mass hp]

theorem layer_support {a T : ι → ℝ} {m Z u : ℝ} (hm : 0 < m)
    (hz : 0 ≤ Z) (hu : 0 ≤ u) (mass : ∑ i ∈ s, a i ≤ 1)
    (count : (s.card : ℝ) ≤ m)
    (localBound : ∀ i ∈ s, T i ≤ 8*(a i+1/m)*Z+256*u) :
    ∑ i ∈ s, T i ≤ 16*Z+256*m*u := by
  have q : ∑ i ∈ s, T i ≤ ∑ i ∈ s, (a i*(8*Z)+(8*(1/m)*Z+256*u)) := by
    apply sum_le_sum
    intro i hi
    linarith only [localBound i hi]
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at q
  have c : (s.card : ℝ)*(1/m) ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_iff₀ hm]; simpa using count
  linarith only [q, mul_le_mul_of_nonneg_right c hz, mul_le_mul_of_nonneg_right mass hz,
    mul_le_mul_of_nonneg_right count hu]




/-- (16) after the six commuting expansions and the depth-three merge. -/
theorem root_charge {A B u Z : ℝ}
    (expansion : |A| ≤ 64*u) (merge : |B| ≤ 3*(8/grid)*Z) :
    |A+B| ≤ 64*u + 24/grid*Z := by
  refine (abs_add_le _ _).trans ?_
  unfold grid at *
  linarith only [expansion,merge]

theorem early_leaf {W l u : ℝ} (hw : W ≤ 8) (hl : l ≤ 1) (hu : 0 ≤ u) :
    2*(W+l)*u ≤ 18*u := by linarith [mul_le_mul_of_nonneg_right (add_le_add hw hl) hu]

/-- (17): projection, correction, off-diagonal, two spectral expansions
and the two residual merges, with their signs absorbed in the errors. -/
theorem internal_charge {p c o x e f W l u b T : ℝ}
    (hw : W ≤ 8) (hl : l ≤ 1) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (proj : |p| ≤ 6*W*u) (corr : |c| ≤ 2*l*T)
    (off : |o| ≤ 2^20*b*(W+l)*u) (split : |x| ≤ 8*W*u)
    (left : |e| ≤ b*(l+8/grid)*T) (right : |f| ≤ b*(l+8/grid)*T) :
    |p+c+o+x+e+f| ≤ (128+9*2^20*b)*u + internal b l*T := by
  have q : 2^20*b*(W+l)*u ≤ 2^20*b*9*u := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : W+l ≤ 9) (by positivity)) hu
  unfold internal
  rw [abs_le] at *
  constructor <;> linarith [mul_le_mul_of_nonneg_right hw hu]

/-- (20): hSum and lSum are values at opposite operators. -/
theorem high_low {total high low hSum lSum w u P Q : ℝ}
    (split : |total-high-low| ≤ 12*w*u) (large : |high-hSum| ≤ 4*w*P)
    (small : |low-lSum| ≤ 6*lam*w*Q) (odd : hSum = -lSum) :
    |total| ≤ 12*w*u + 4*w*P + 6*lam*w*Q := by
  rw [abs_le] at *
  constructor <;> linarith

def nodeCoeff (a v w m : ℝ) : ℝ :=
  64*a*v/lam + 32*w/m + 48*lam*w*(a+1/m)

/-- (21), including the u charge. The support inequality is cross-multiplied
so this also permits zero-weight subtrees. -/
theorem node_charge {a v w t m u Z P Q : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 9) (hu : 0 ≤ u) (hz : 0 ≤ Z)
    (support : lam*w*t ≤ 2*a*v)
    (p : P ≤ 8*(t+1/m)*Z+256*u) (q : Q ≤ 8*(a+1/m)*Z+256*u) :
    12*w*u + 4*w*P + 6*lam*w*Q ≤ nodeCoeff a v w m*Z + 2^15*u := by
  have l : 0 < lam := by unfold lam; norm_num
  have q₁ := mul_le_mul_of_nonneg_left p hw
  have q₂ := mul_le_mul_of_nonneg_left q (mul_nonneg l.le hw)
  have s := mul_le_mul_of_nonneg_right support hz
  have ub := mul_le_mul_of_nonneg_right hw' hu
  unfold nodeCoeff
  unfold lam at *
  simp only [div_eq_mul_inv, one_mul] at q₁ q₂ ⊢
  linarith only [q₁,q₂,s,ub,hu]

/-- Sum over the merge nodes of one binary level in one leaf. -/
theorem merge_level {a H l m : ℝ} {v : ι → ℝ}
    (ha : 0 ≤ a) (hm : 0 < m) (hw : ∑ i ∈ s, w i ≤ 9)
    (hv : ∑ i ∈ s, v i ≤ H+l) :
    ∑ i ∈ s, nodeCoeff a (v i) (w i) m ≤
      64*a*(H+l)/lam + 288/m + 432*lam*(a+1/m) := by
  unfold nodeCoeff
  simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul, ← mul_sum]
  have lp : 0 < lam := by unfold lam; norm_num
  have p := mul_le_mul_of_nonneg_left hv (show 0 ≤ 64*a*lam⁻¹ by positivity)
  have q := mul_le_mul_of_nonneg_left hw (show 0 ≤ 32*m⁻¹+48*lam*(a+m⁻¹) by positivity)
  linarith only [p,q]


/-- (22) with actual leaf count, hence valid after dropping early stops. -/
theorem all_leaves {a H cost : ι → ℝ} {m b : ℝ}
    (bn : 0 ≤ b) (hb : b ≤ 2^49)
    (count : (s.card : ℝ)/m ≤ 1/2^256)
    (mass : ∑ i ∈ s, a i ≤ 1) (loss : ∑ i ∈ s, a i*H i ≤ 1/2^192)
    (levels : ∀ i ∈ s, cost i ≤ b*(64*a i*(H i+remCost depth)/lam +
      288/m + 432*lam*(a i+1/m))) :
    ∑ i ∈ s, cost i < 1/2^24 := by
  refine lt_of_le_of_lt (sum_le_sum levels) ?_
  refine lt_of_le_of_lt ?_ (leaf_budget hb bn count)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ bn
  have lp : 0 < lam := by unfold lam; norm_num
  have rn := (rem_bounds depth le_rfl).1
  have q := mul_le_mul_of_nonneg_right mass
    (show 0 ≤ 64*remCost depth*lam⁻¹+432*lam from
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) rn) (inv_nonneg.mpr lp.le))
        (mul_nonneg (by norm_num) lp.le))
  have p := mul_le_mul_of_nonneg_right loss (show 0 ≤ 64*lam⁻¹ from mul_nonneg (by norm_num) (inv_nonneg.mpr lp.le))
  simp only [div_eq_mul_inv, mul_add, mul_assoc, sum_add_distrib, ← mul_sum,
    ← sum_mul, sum_const, nsmul_eq_mul, one_mul]
  linarith only [q,p]

theorem internal_layer {a T cost : ι → ℝ} {m Z u b : ℝ} (hm : 0 < m)
    (hz : 0 ≤ Z) (hu : 0 ≤ u) (bn : 0 ≤ b)
    (mass : ∑ i ∈ s, a i ≤ 1) (count : (s.card : ℝ) ≤ m)
    (support : ∀ i ∈ s, T i ≤ 8*(a i+1/m)*Z+256*u)
    (charges : ∀ i ∈ s, cost i ≤ (128+9*2^20*b)*u + internal b (remCost depth)*T i) :
    ∑ i ∈ s, cost i ≤ 16*internal b (remCost depth)*Z + 2^32*(1+b)*m*u := by
  have q := sum_le_sum charges
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at q
  have t := layer_support hm hz hu mass count support
  have rn := (rem_bounds depth le_rfl).1
  have rp := (rem_bounds depth le_rfl).2.2
  have g : 0 ≤ 8/grid ∧ 8/grid ≤ 1 := by unfold grid; norm_num
  have ip : 0 ≤ internal b (remCost depth) := by
    unfold internal
    have := g.1
    positivity
  have ib : internal b (remCost depth) ≤ 2+4*b := by
    unfold internal
    linarith only [rp,mul_le_mul_of_nonneg_left (add_le_add rp g.2) bn]
  have c := mul_le_mul_of_nonneg_right count
    (show 0 ≤ (128+9*2^20*b)*u by positivity)
  have mu := mul_nonneg hm.le hu
  linarith only [q,c, mul_le_mul_of_nonneg_left t ip,
    mul_le_mul_of_nonneg_right ib mu, mu, mul_nonneg bn mu]




/-- (19) and the balanced binary merges, after telescoping. -/
theorem leaf_charge {Z m u W value centered : ℝ} {c e : ι → ℝ}
    (hu : 0 ≤ u) (hw : W ≤ 8) (count : (s.card : ℝ) ≤ m)
    (shift : |value-centered| ≤ 6*W*u) (tel : centered = ∑ i ∈ s, e i)
    (charges : ∀ i ∈ s, |e i| ≤ c i*Z + 2^15*u) :
    |value| ≤ (∑ i ∈ s, c i)*Z + (48+2^15*m)*u := by
  have q := (abs_sum_le_sum_abs _ _).trans (sum_le_sum charges)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, ← tel] at q
  rw [abs_le] at *
  constructor <;> linarith [mul_le_mul_of_nonneg_right hw hu,
    mul_le_mul_of_nonneg_right count hu]

theorem terminal_total {Z m u : ℝ} {value c : ι → ℝ}
    (hu : 0 ≤ u) (hz : 0 ≤ Z) (hm : 1 ≤ m) (count : (s.card : ℝ) ≤ m)
    (small : ∑ i ∈ s, c i ≤ 1/2^24)
    (charges : ∀ i ∈ s, |value i| ≤ c i*Z + (48+2^15*m)*u) :
    |∑ i ∈ s, value i| ≤ (1/2^24)*Z + m*(48+2^15*m)*u := by
  have q := (abs_sum_le_sum_abs _ _).trans (sum_le_sum charges)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at q
  have pos : 0 ≤ 48+2^15*m := by linarith
  linarith only [q,mul_le_mul_of_nonneg_right small hz,
    mul_le_mul_of_nonneg_right count (mul_nonneg pos hu)]

theorem telescope {X : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (step : ∀ k < n, |X k-X (k+1)| ≤ C) : |X 0-X n| ≤ n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih fun k hk => step k (by omega)
    specialize step n (by omega)
    push_cast
    rw [abs_le] at *
    constructor <;> linarith

theorem noise_budget {m b n : ℝ} (hm : 1 ≤ m) (hb : b ≤ m)
    (hn : 0 ≤ n) (hn' : n ≤ m) :
    64+n*(2^32*(1+b)*m)+m*(48+2^15*m) ≤ 2^40*m^4 := by
  have h0 : 0 ≤ m := by linarith
  have h1 := pow_le_pow_right₀ hm (by decide : 1 ≤ 4)
  have h2 := pow_le_pow_right₀ hm (by decide : 2 ≤ 4)
  have h3 := pow_le_pow_right₀ hm (by decide : 3 ≤ 4)
  have q := mul_le_mul_of_nonneg_right hb (mul_nonneg hn h0)
  have r := mul_le_mul_of_nonneg_right hn' (mul_nonneg (by linarith : 0 ≤ 1+m) h0)
  linarith only [h1,h2,h3,q,r,hm]

/-- X k includes frozen early leaves, so only active nodes incur a step
charge. The local data and telescoping are required on ONE fixed tree. -/
theorem per_piece {X : ℕ → ℝ} {δ Z u b m : ℝ}
    (hu : 0 ≤ u) (hz : 0 ≤ Z) (hm : 1 ≤ m) (hb : b ≤ m)
    (hn : (depth : ℝ) ≤ m) (blog : b ≤ 2^49)
    (root : |X 0+δ| ≤ 64*u+24/grid*Z)
    (step : ∀ k < depth, |X k-X (k+1)| ≤
      16*internal b (remCost depth)*Z + 2^32*(1+b)*m*u)
    (last : |X depth| ≤ (1/2^24)*Z + m*(48+2^15*m)*u) :
    |δ| ≤ (1/2^20)*Z + 2^40*m^4*u := by
  have mid := telescope step
  have n := mul_le_mul_of_nonneg_right
    (noise_budget hm hb (Nat.cast_nonneg depth) hn) hu
  have i := mul_le_mul_of_nonneg_right (internal_budget blog).le hz
  rw [abs_le] at *
  constructor <;> linarith only [root,mid,last,n,i,hz]


/-- For nonincreasing threshold traces, the part of h above trace 1/2
pays for all upward increments. A one-sided estimate suffices. -/
def potential (x : ℝ) : ℝ := h (max x (1/2))

theorem h_rising {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ 1/2) :
    h x ≤ h y := by
  have q := mul_nonneg (sub_nonneg.mpr xy) (show 0 ≤ 1-x-y by linarith)
  nlinarith only [q,h_sq hx (by linarith),h_sq (show 0 ≤ y by linarith)
    (by linarith),h_nonneg y,h_nonneg x]

theorem h_falling {x y : ℝ} (hx : 1/2 ≤ x) (xy : x ≤ y) (hy : y ≤ 1) :
    h y ≤ h x := by
  have q := mul_nonneg (sub_nonneg.mpr xy) (show 0 ≤ x+y-1 by linarith)
  nlinarith only [q,h_sq (show 0 ≤ x by linarith) (by linarith),
    h_sq (show 0 ≤ y by linarith) hy,h_nonneg y,h_nonneg x]

theorem cell_bound {x y z : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z)
    (hz : z ≤ 1) : h x - (potential x - potential z) ≤ h y := by
  unfold potential
  have mono : h (max z (1/2)) ≤ h (max y (1/2)) :=
    h_falling (le_max_right _ _) (max_le_max yz le_rfl) (max_le hz (by norm_num))
  rcases le_total y (1/2) with a | a
  · rw [max_eq_right a] at mono
    rw [max_eq_right (xy.trans a)]
    linarith only [mono,h_rising hx xy a]
  · rw [max_eq_left a] at mono
    rcases le_total x (1/2) with b | b
    · rw [max_eq_right b]
      linarith only [mono,h_rising hx b le_rfl]
    · rw [max_eq_left b]
      linarith only [mono]

/-- y i is the mean of h on the i-th cell. The only integration rule
needed for discretization is that this mean respects pointwise lower
bounds on the range of the monotone trace in the cell. Set R n = 0
to omit the final grid endpoint. -/
theorem grid_error {n : ℕ} (hn : 0 < (n : ℝ)) {R y : ℕ → ℝ}
    (rangeR : ∀ i ≤ n, 0 ≤ R i ∧ R i ≤ 1)
    (mean : ∀ i < n, ∀ c : ℝ, (∀ t, R (i+1) ≤ t → t ≤ R i → c ≤ h t) → c ≤ y i) :
    (∑ i ∈ range n, h (R (i+1))) / n ≤ (∑ i ∈ range n, y i) / n + 1/n := by
  have q : ∑ i ∈ range n, h (R (i+1)) ≤
      ∑ i ∈ range n, (y i + (potential (R (i+1))-potential (R i))) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [← sub_le_iff_le_add]
    exact mean i hi' _ fun _ a b =>
      cell_bound (rangeR _ hi').1 a b (rangeR _ hi'.le).2
  rw [sum_add_distrib, sum_range_sub (fun i => potential (R i))] at q
  rw [← add_div, div_le_div_iff_of_pos_right hn]
  have p : potential (R n) ≤ 1/2 :=
    h_half (le_trans (rangeR n le_rfl).1 (le_max_left _ _))
      (max_le (rangeR n le_rfl).2 (by norm_num))
  have z : 0 ≤ potential (R 0) := h_nonneg _
  linarith

theorem child_mesh {a b x y X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1)
    (left : x ≤ X + 1/grid) (right : y ≤ Y + 1/grid) :
    a*x+b*y ≤ a*X+b*Y + 1/grid := by
  linarith only [mul_le_mul_of_nonneg_left left ha, mul_le_mul_of_nonneg_left right hb,
    congrArg (fun z : ℝ => z*(1/grid)) sum]


/-- A concrete realization of the moment interface for finite quadrature.
This does not assert exactness of any operator spectral quadrature. -/
theorem finite_moments {R t p : ι → ℝ} {x energy : ℝ}
    (pos : ∀ i ∈ s, 0 ≤ p i) (prob : ∑ i ∈ s, p i = 1)
    (bounds : ∀ i ∈ s, 0 ≤ R i ∧ R i ≤ 1 ∧ R i ≤ 3*x ∧
      1-R i ≤ 3*(1-x) ∧ 0 ≤ t i ∧ t i ≤ 1)
    (mean : ∑ i ∈ s, p i*R i = x)
    (corr : ∑ i ∈ s, p i*((1-2*t i)*(R i-x)) = 2*energy) :
    MomentLaw x energy (∑ i ∈ s, p i*(R i-x)^2) (∑ i ∈ s, p i*h (R i)) := by
  intro a b c e f test
  have q : 0 ≤ ∑ i ∈ s, (p i*a + b*(p i*R i) + c*(p i*((1-2*t i)*(R i-x))) +
      e*(p i*(R i-x)^2) + f*(p i*h (R i))) := by
    apply sum_nonneg
    intro i hi
    obtain ⟨l,u,j,k,m,n⟩ := bounds i hi
    linarith only [mul_nonneg (pos i hi) (test _ _ l u j k m n)]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, prob, mean, corr, one_mul] at q
  exact q

/-- The two terms of the scalar recurrence are computed with the same
weights. C may omit children that stop early, by nonnegativity. -/
theorem weighted_tree {X : ℕ → ℝ} {nodes : ℕ → Finset ι} {a H C : ℕ → ι → ℝ}
    (base : X 0 ≤ 4)
    (active : ∀ k < depth, X k = ∑ i ∈ nodes k, a k i*H k i)
    (nextLevel : ∀ k < depth, X (k+1) ≤ ∑ i ∈ nodes k, a k i*C k i)
    (pos : ∀ k < depth, ∀ i ∈ nodes k, 0 ≤ a k i)
    (mass : ∀ k < depth, ∑ i ∈ nodes k, a k i ≤ 1)
    (localBound : ∀ k < depth, ∀ i ∈ nodes k,
      C k i ≤ (1-gamma)*H k i + 64*rho + 8/grid) :
    X depth < 1/2^192 := by
  apply tree_loss base
  intro k hk
  rw [active k hk]
  exact (nextLevel k hk).trans (layer_contraction (pos k hk) (mass k hk) (localBound k hk))

end EMG.Compression
end
