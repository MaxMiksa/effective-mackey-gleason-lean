import EffectiveMackeyGleason.SharedKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Normalization and change of marginal for the shared-line kernels. -/
noncomputable section
namespace EMG.SharedLine
open MeasureTheory Set

theorem weight_mass : (∫ u in (0:ℝ)..1, weight u) = 1 := by
  have d : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => (x^3+x)/2) (weight u) u := by
    intro u _
    convert (((hasDerivAt_id' u).pow 3).add (hasDerivAt_id' u)).div_const 2 using 1
    unfold weight
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((show Continuous weight by unfold weight; fun_prop).intervalIntegrable _ _)]
  norm_num

theorem beta_mass : (∫ u in (0:ℝ)..1, 6*u*(1-u)) = 1 := by
  have d : ∀ u ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun x : ℝ => 3*x^2-2*x^3) (6*u*(1-u)) u := by
    intro u _
    convert (((hasDerivAt_id' u).pow 2).const_mul 3).sub
      (((hasDerivAt_id' u).pow 3).const_mul 2) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((show Continuous (fun u : ℝ => 6*u*(1-u)) by fun_prop).intervalIntegrable _ _)]
  norm_num

def density (v u : ℝ) := weight v * (2*u/v^2)

theorem tail_integral {u : ℝ} (hu : 0 < u) (hi : u ≤ 1) :
    (∫ v in Ioc u 1, density v u) = tail u := by
  have pos : ∀ v ∈ uIcc u 1, 0 < v := by
    rw [uIcc_of_le hi]
    exact fun v hv => hu.trans_le hv.1
  have d : ∀ v ∈ uIcc u 1,
      HasDerivAt (fun x : ℝ => 3*u*x - u*x⁻¹) (density v u) v := by
    intro v hv
    have nv := (pos v hv).ne'
    convert ((hasDerivAt_id' v).const_mul (3*u)).sub
      (((hasDerivAt_id' v).inv nv).const_mul u) using 1
    unfold density weight
    field_simp
    ring
  have c : ContinuousOn (fun v => density v u) (uIcc u 1) := by
    unfold density weight
    exact (by fun_prop : ContinuousOn (fun v : ℝ => (3*v^2+1)/2) _).mul
      (continuousOn_const.div (continuousOn_id.pow 2) (fun v hv => pow_ne_zero _ (pos v hv).ne'))
  rw [← intervalIntegral.integral_of_le hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  unfold tail
  field_simp
  ring

abbrev heights := volume.restrict (Ioc (0:ℝ) 1)

def triangle (h : ℝ → ℝ) (v u : ℝ) :=
  (Ioc u 1).indicator (fun s => density s u * h u) v

theorem column (h : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ v, triangle h v u ∂heights) = tail u * h u := by
  unfold triangle heights
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc,max_eq_left hu.1.le,min_self,integral_mul_const,tail_integral hu.1 hu.2]

theorem real_marginal {h : ℝ → ℝ}
    (i : Integrable (Function.uncurry (triangle h)) (heights.prod heights)) :
    (∫ v, ∫ u, triangle h v u ∂heights ∂heights) =
      ∫ u, tail u * h u ∂heights := by
  rw [integral_integral_swap i]
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ hu => column h hu)

end EMG.SharedLine
