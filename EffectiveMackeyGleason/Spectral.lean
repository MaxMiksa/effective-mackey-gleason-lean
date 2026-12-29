import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace EMG
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The digit at position n has weight 2^(-n-1). -/
def weight (n : ℕ) : ℝ := (1/2 : ℝ)^n * (1/2)

theorem weight_sum : HasSum weight 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
  norm_num at h
  exact h

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

/-- Spectral data on the real self-adjoint space. The digits encode the
normalized positive part; the negative part is read at the opposite argument. -/
structure Spectrum (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  proj : X → Prop
  orth : X → X → Prop
  positive : X → Prop
  zero : proj 0
  sum_proj : ∀ {x y}, proj x → proj y → orth x y → proj (x + y)
  unit : ∀ {p}, proj p → ‖p‖ ≤ 1
  split : ∀ x, ‖x‖ ≤ 1 → ∃ a b, positive a ∧ positive b ∧ ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ x = a - b
  peel : ∀ x, positive x → ‖x‖ ≤ 1 →
    ∃ p y, proj p ∧ positive y ∧ ‖y‖ ≤ 1 ∧ x = (1/2 : ℝ) • (p + y)
  amp : X → ℝ
  digit : X → ℕ → X
  amp_nonneg : ∀ x, 0 ≤ amp x
  amp_le : ∀ x, amp x ≤ ‖x‖
  is_digit : ∀ x n, proj (digit x n)
  radial : ∀ t : ℝ, 0 < t → ∀ x, amp (t • x) = t * amp x ∧ digit (t • x) = digit x
  at_proj : ∀ p, proj p → p ≠ 0 → amp p = 1 ∧ amp (-p) = 0 ∧ ∀ n, digit p n = p
  expansion : ∀ x, HasSum (fun n => weight n •
    (amp x • digit x n - amp (-x) • digit (-x) n)) x

def Homog (F : X → ℝ) := ∀ (t : ℝ) (x : X), F (t • x) = t * F x

def defect (F : X → ℝ) (x y : X) := F (x + y) - F x - F y

def Growth (F : X → ℝ) (B : ℝ) := ∀ x, |F x| ≤ B * ‖x‖

def Quasi (F : X → ℝ) (q : ℝ) :=
  ∀ x y, |defect F x y| ≤ q * (‖x‖ + ‖y‖)

def MaxBound (F : X → ℝ) (q : ℝ) :=
  ∀ x y, |defect F x y| ≤ q * max ‖x‖ ‖y‖

structure Data (S : Spectrum X) (μ : X → ℝ) (B ε : ℝ) : Prop where
  bound_nonneg : 0 ≤ B
  error_nonneg : 0 ≤ ε
  zero : μ 0 = 0
  bound : ∀ p, S.proj p → |μ p| ≤ B
  add : ∀ p q, S.proj p → S.proj q → S.orth p q → |defect μ p q| ≤ ε

def Fits (S : Spectrum X) (μ : X → ℝ) (φ : X →L[ℝ] ℝ) (r : ℝ) :=
  ∀ p, S.proj p → |μ p - φ p| ≤ r

variable (S : Spectrum X) (μ : X → ℝ)

def term (x : X) (n : ℕ) : ℝ :=
  weight n * (S.amp x * μ (S.digit x n) - S.amp (-x) * μ (S.digit (-x) n))

def lift (x : X) : ℝ := ∑' n, term S μ x n

variable {S μ} {B ε : ℝ}

theorem term_bound (_hb : 0 ≤ B) (x : X) (n : ℕ)
    (hp : |μ (S.digit x n)| ≤ B) (hn : |μ (S.digit (-x) n)| ≤ B) :
    ‖term S μ x n‖ ≤ weight n * (2 * B * ‖x‖) := by
  rw [Real.norm_eq_abs, term, abs_mul, abs_of_nonneg (weight_nonneg n)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg n)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (S.amp_nonneg x), abs_mul, abs_of_nonneg (S.amp_nonneg (-x))]
  have h₁ := mul_le_mul (S.amp_le x) hp (abs_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul (S.amp_le (-x)) hn (abs_nonneg _) (norm_nonneg _)
  rw [norm_neg] at h₂
  linarith

theorem lift_sum (h : Data S μ B ε) (x : X) : HasSum (term S μ x) (lift S μ x) := by
  apply Summable.hasSum
  exact Summable.of_norm_bounded _ (weight_sum.mul_right (2 * B * ‖x‖)).summable
    (fun n => term_bound h.bound_nonneg x n (h.bound _ (S.is_digit _ _)) (h.bound _ (S.is_digit _ _)))

theorem lift_growth (h : Data S μ B ε) : Growth (lift S μ) (2 * B) := by
  intro x
  have b := (lift_sum h x).norm_le_of_bounded (weight_sum.mul_right (2 * B * ‖x‖))
    (fun n => term_bound h.bound_nonneg x n (h.bound _ (S.is_digit _ _)) (h.bound _ (S.is_digit _ _)))
  simpa only [one_mul, Real.norm_eq_abs] using b

theorem lift_proj (h : Data S μ B ε) {p : X} (hp : S.proj p) : lift S μ p = μ p := by
  by_cases hz : p = 0
  · subst p
    simpa [h.zero] using abs_nonpos_iff.mp (show |lift S μ 0| ≤ 0 by simpa using lift_growth h 0)
  obtain ⟨ha, hb, hd⟩ := S.at_proj p hp hz
  apply (lift_sum h p).unique
  unfold term
  simpa [ha, hb, hd] using weight_sum.mul_right (μ p)

theorem lift_homog (h : Data S μ B ε) : Homog (lift S μ) := by
  have pos (t : ℝ) (ht : 0 < t) (x : X) : lift S μ (t • x) = t * lift S μ x := by
    obtain ⟨ha, hd⟩ := S.radial t ht x
    obtain ⟨ha', hd'⟩ := S.radial t ht (-x)
    apply (lift_sum h _).unique
    convert (lift_sum h x).mul_left t using 1
    funext n
    simp only [term, ← smul_neg, ha, hd, ha', hd']
    ring
  intro t x
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have neg (y : X) : lift S μ (-y) = -lift S μ y := by
      apply (lift_sum h _).unique
      convert (lift_sum h y).neg using 1
      funext n
      simp only [term, neg_neg]
      ring
    simpa [neg] using pos (-t) (neg_pos.mpr ht) (-x)
  · subst t
    simp [lift_proj h S.zero, h.zero]
  · exact pos t ht x

theorem spectral_transfer (h : Data S μ B ε) (φ : X →L[ℝ] ℝ) {v : ℝ} (hv : 0 ≤ v)
    (x : X) (hp : ∀ n, |μ (S.digit x n) - φ (S.digit x n)| ≤ v)
    (hn : ∀ n, |μ (S.digit (-x) n) - φ (S.digit (-x) n)| ≤ v) :
    |lift S μ x - φ x| ≤ 2 * v * ‖x‖ := by
  have hs : HasSum (term S (fun p => μ p - φ p) x) (lift S μ x - φ x) := by
    convert (lift_sum h x).sub ((S.expansion x).map φ φ.continuous) using 1
    funext n
    simp only [Function.comp_apply, term, map_smul, map_sub, smul_eq_mul]
    ring
  have H := hs.norm_le_of_bounded (weight_sum.mul_right (2 * v * ‖x‖))
    (fun n => term_bound (S := S) (μ := fun p => μ p - φ p) hv x n (hp n) (hn n))
  simpa only [Real.norm_eq_abs, one_mul] using H

theorem dual_bound (φ : X →L[ℝ] ℝ) {v : ℝ} (hv : 0 ≤ v)
    (b : ∀ p, S.proj p → |φ p| ≤ v) : ‖φ‖ ≤ 2 * v := by
  apply φ.opNorm_le_bound (by positivity)
  intro x
  have hs : HasSum (term S (fun p => φ p) x) (φ x) := by
    simpa only [term, Function.comp_def, map_smul, map_sub, smul_eq_mul] using
      (S.expansion x).map φ φ.continuous
  simpa only [one_mul] using hs.norm_le_of_bounded (weight_sum.mul_right (2 * v * ‖x‖))
    (fun n => term_bound (S := S) (μ := fun p => φ p) hv x n
      (b _ (S.is_digit _ _)) (b _ (S.is_digit _ _)))

theorem fit_norm (h : Data S μ B ε) {φ : X →L[ℝ] ℝ} {v : ℝ}
    (hv : 0 ≤ v) (fit : Fits S μ φ v) : ‖φ‖ ≤ 2 * (B + v) := by
  apply dual_bound (S := S) φ (add_nonneg h.bound_nonneg hv)
  intro p hp
  have a := abs_le.mp (fit p hp)
  have b := abs_le.mp (h.bound p hp)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exact_unique {φ ψ : X →L[ℝ] ℝ} (a : Fits S μ φ 0) (b : Fits S μ ψ 0) : φ = ψ := by
  have h := dual_bound (S := S) (φ - ψ) le_rfl (by
    intro p hp
    have ha := sub_eq_zero.mp (abs_nonpos_iff.mp (a p hp))
    have hb := sub_eq_zero.mp (abs_nonpos_iff.mp (b p hp))
    simp [← ha, ← hb] )
  ext x
  have H := (φ - ψ).le_opNorm x
  have h' : ‖φ - ψ‖ ≤ 0 := by simpa using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (H.trans (mul_nonpos_of_nonpos_of_nonneg h' (norm_nonneg _))))

end EMG
