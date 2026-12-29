import EffectiveMackeyGleason.JointMesh
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact integration of the positive increments and upward rounding. -/

open MeasureTheory Set intervalIntegral
noncomputable section
namespace EffectiveMackeyGleason.Joint

theorem square_part_integral (s w : ℝ) (hs : 0 < s) :
    (∫ u in (0:ℝ)..1, max (s*u-w) 0) =
      ((max (s-w) 0)^2 - (max (-w) 0)^2)/(2*s) := by
  have lin (x : ℝ) (hx : x ≤ 1) (hw : w ≤ s*x) :
      (∫ u in x..1, max (s*u-w) 0) = s*((1^2-x^2)/2) - (1-x)*w := by
    rw [integral_congr (g := fun u => s*u-w) (by
      rw [uIcc_of_le hx]
      intro u hu
      exact max_eq_left (sub_nonneg.mpr (hw.trans (mul_le_mul_of_nonneg_left hu.1 hs.le)))),
      integral_sub ((continuous_const.mul continuous_id').intervalIntegrable x 1)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
  have flat (x : ℝ) (hx : 0 ≤ x) (hw : s*x ≤ w) :
      (∫ u in (0:ℝ)..x, max (s*u-w) 0) = 0 := by
    rw [integral_congr (g := fun _ => (0:ℝ)) (by
      rw [uIcc_of_le hx]
      intro u hu
      exact max_eq_right (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hu.2 hs.le).trans hw)))]
    simp
  rcases le_total w 0 with hw | hw
  · rw [lin 0 zero_le_one (by linarith), max_eq_left (by linarith : 0 ≤ s-w),
      max_eq_left (neg_nonneg.mpr hw)]
    field_simp
    ring
  rw [max_eq_right (neg_nonpos.mpr hw)]
  rcases le_total s w with he | he
  · rw [flat 1 zero_le_one (by linarith), max_eq_right (sub_nonpos.mpr he)]
    norm_num
  have c : Continuous (fun u : ℝ => max (s*u-w) 0) := by fun_prop
  have e : s*(w/s) = w := by field_simp
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (w/s)) (c.intervalIntegrable _ 1),
    flat _ (div_nonneg hw hs.le) e.le, lin _ ((div_le_iff₀ hs).mpr (by linarith)) e.ge,
    max_eq_left (sub_nonneg.mpr he)]
  field_simp
  ring

theorem ceil_div_bound (x d : ℕ) (hd : 0 < d) :
    x ≤ (x + (d-1))/d * d := by
  have rem := Nat.mod_lt (x+(d-1)) hd
  have eq := Nat.mod_add_div (x+(d-1)) d
  rw [Nat.mul_comm d] at eq
  omega

theorem cast_positive (x y : ℕ) :
    ((x-y : ℕ) : ℝ) = max ((x:ℝ)-y) 0 := by
  rcases le_total x y with e | e
  · rw [Nat.sub_eq_zero_of_le e, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast e))]
  · rw [Nat.cast_sub e, max_eq_left (sub_nonneg.mpr (by exact_mod_cast e))]

theorem increment_bound {a : ℕ} (ha : 0 < a) (b q : ℕ) :
    (∫ u in (0:ℝ)..1, max (2*(a:ℝ)*u-((b:ℝ)-q)) 0) ≤ increment a b q := by
  rw [square_part_integral _ _ (by positivity), div_le_iff₀ (by positivity)]
  let x := 2*a+q-b
  let y := q-b
  have h : x*x ≤ y*y + increment a b q * (4*a) := by
    have e : x*x-y*y ≤ increment a b q * (4*a) :=
      ceil_div_bound (x*x-y*y) (4*a) (by omega)
    omega
  have hr : (x:ℝ)*x ≤ (y:ℝ)*y + (increment a b q:ℝ) * (4*(a:ℝ)) := by exact_mod_cast h
  dsimp [x,y] at hr
  rw [cast_positive, cast_positive] at hr
  push_cast at hr
  rw [show 2*(a:ℝ)-(b-q) = 2*a+q-b by ring, neg_sub]
  linarith

end EffectiveMackeyGleason.Joint
