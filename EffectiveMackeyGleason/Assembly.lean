import EffectiveMackeyGleason.Equivalence
import Mathlib.Tactic.GCongr

noncomputable section
namespace EMG
open Finset
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def OnBall (F : X → ℝ) (T : ℝ) :=
  ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |defect F x y| ≤ T

omit [NormedSpace ℝ X] in
theorem ball_cost {F : X → ℝ} {B : ℝ} (hb : 0 ≤ B) (h : Growth F B) : OnBall F (8*B) := by
  intro x y hx hy
  have U := abs_le.mp ((h (x+y)).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le x y).trans (add_le_add hx hy)) hb))
  have V := abs_le.mp ((h x).trans (mul_le_of_le_one_right hb hx))
  have W := abs_le.mp ((h y).trans (mul_le_of_le_one_right hb hy))
  unfold defect
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rescale {F : X → ℝ} {T : ℝ} (h : Homog F) (a : OnBall F T) : MaxBound F T := by
  intro x y
  let r := max ‖x‖ ‖y‖
  have hx : ‖x‖ ≤ r := le_max_left _ _
  have hy : ‖y‖ ≤ r := le_max_right _ _
  by_cases hr : 0 < r
  · have sc (z : X) (hz : ‖z‖ ≤ r) : ‖r⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hr,mul_one]
      exact hz
    have b := a _ _ (sc x hx) (sc y hy)
    rw [defect, ← smul_add, h, h, h, ← mul_sub, ← mul_sub, abs_mul,
      abs_of_pos (by positivity), inv_mul_le_iff₀ hr, mul_comm r] at b
    exact b
  · have h₁ := norm_le_zero_iff.mp (hx.trans (le_of_not_gt hr))
    have h₂ := norm_le_zero_iff.mp (hy.trans (le_of_not_gt hr))
    simp [h₁,h₂,defect,homog_zero h]

/-- Scalar center accounting. The partition may vary with the tested pair. -/
structure Pieces (z T u m J : ℝ) where
  count : ℕ
  cap : (count : ℝ) ≤ J
  values : Fin count → ℝ
  costs : Fin count → ℝ
  directSum : ∑ i, costs i ≤ T + 8*(J+1)*u
  glue : |z - ∑ i, values i| ≤ 8*(J+1)*u
  tree : ∀ i, |values i| ≤ costs i / 2^20 + 2^40 * m^4 * u

theorem partition_cost {z T u m J : ℝ} (w : Pieces z T u m J) (hu : 0 ≤ u) :
    |z| ≤ (T + 8*(J+1)*u)/2^20 + 2^40 * J * m^4 * u + 8*(J+1)*u := by
  have hv := (abs_sum_le_sum_abs w.values univ).trans
    (sum_le_sum (fun i _ => w.tree i))
  simp only [div_eq_mul_inv] at hv
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  have c := mul_le_mul_of_nonneg_right w.cap (show 0 ≤ 2^40 * m^4 * u by positivity)
  have h := abs_le.mp hv
  have g := abs_le.mp w.glue
  exact abs_le.mpr ⟨by linarith [w.directSum], by linarith [w.directSum]⟩

theorem absorb_cost {T u m J : ℝ} (hu : 0 ≤ u) (hm : 1 ≤ m) (hj : 1 ≤ J)
    (a : T ≤ (T + 8*(J+1)*u)/2^20 + 2^40 * J * m^4 * u + 8*(J+1)*u) :
    T ≤ 2^44 * J * m^4 * u := by
  have j := mul_le_mul_of_nonneg_right hj hu
  have p := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=4) hm)
    (mul_nonneg (show 0 ≤ J by linarith) hu)
  linarith

def FiniteTree (F : X → ℝ) (u m J : ℝ) : Prop :=
  ∃ T, IsLeast {t | OnBall F t} T ∧
    ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Nonempty (Pieces (defect F x y) T u m J)

omit [NormedSpace ℝ X] in
theorem finite_absorption {F : X → ℝ} {u m J : ℝ} (hu : 0 ≤ u) (hm : 1 ≤ m) (hj : 1 ≤ J)
    (a : FiniteTree F u m J) : OnBall F (2^44 * J * m^4 * u) := by
  obtain ⟨T,ht,part⟩ := a
  have h := absorb_cost (T:=T) hu hm hj (ht.2 (by
    intro x y hx hy
    exact partition_cost (part x y hx hy).some hu))
  intro x y hx hy
  exact (ht.1 x y hx hy).trans h

/-- Three fixed images: the two compressions and the off-diagonal. -/
structure Images (F : X → ℝ) (u : ℝ) where
  left : X →ₗ[ℝ] X
  right : X →ₗ[ℝ] X
  off : X →ₗ[ℝ] X
  leftCost : OnBall (F ∘ left) (256*u)
  rightCost : OnBall (F ∘ right) (256*u)
  rectangle : OnBall (F ∘ off) (2^20*u)
  digitCost : ∀ x, |F x - F (left x) - F (right x) - F (off x)| ≤
    (16 + 6 * 2^20) * u * ‖x‖

theorem infinite_bound {F : X → ℝ} {u : ℝ} (hu : 0 ≤ u) (w : Images F u) :
    OnBall F (2^30*u) := by
  intro x y hx hy
  have d (z : X) (r : ℝ) (hz : ‖z‖ ≤ r) :=
    abs_le.mp ((w.digitCost z).trans (mul_le_mul_of_nonneg_left hz (by positivity)))
  have a := d x 1 hx
  have b := d y 1 hy
  have c := d (x+y) (1+1) ((norm_add_le _ _).trans (add_le_add hx hy))
  have l := abs_le.mp (w.leftCost x y hx hy)
  have r := abs_le.mp (w.rightCost x y hx hy)
  have o := abs_le.mp (w.rectangle x y hx hy)
  simp only [defect, Function.comp_apply] at l r o ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

structure TypeSplit (F : X → ℝ) (u m J : ℝ) where
  fin : X →ₗ[ℝ] X
  inf : X →ₗ[ℝ] X
  tree : FiniteTree (F ∘ fin) u m J
  images : Images (F ∘ inf) u
  join : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    |defect F x y - defect (F ∘ fin) x y - defect (F ∘ inf) x y| ≤ 24*u

theorem bw_assembly {F : X → ℝ} {u m J : ℝ} (h : Homog F)
    (hu : 0 ≤ u) (hm : 1 ≤ m) (hj : 1 ≤ J) (w : TypeSplit F u m J) :
    MaxBound F (2^60 * J * m^5 * u) := by
  apply rescale h
  intro x y hx hy
  have a := abs_le.mp (finite_absorption hu hm hj w.tree x y hx hy)
  have b := abs_le.mp (infinite_bound hu w.images x y hx hy)
  have d := abs_le.mp (w.join x y hx hy)
  have j := mul_le_mul_of_nonneg_right hj hu
  have p := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=4) hm)
    (mul_nonneg (show 0 ≤ J by linarith) hu)
  have t := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ J*m^4*u from mul_nonneg (mul_nonneg (by linarith) (by positivity)) hu)
  rw [pow_succ m 4]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end EMG
