import EffectiveMackeyGleason.PlaneExtension
import EffectiveMackeyGleason.RayFieldGeometry
import EffectiveMackeyGleason.TightCharge

noncomputable section
namespace EMG.FinitePlane
open Operator Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {n : ℕ}
set_option maxHeartbeats 1300000

open RayField ComplexCharts NineRays

variable {f : Proj (Mat n) → ℝ} {B ε : ℝ}

/-- A common ambient functional for a supported three-dimensional chart.
The same datum is used on every chart; the chart need not preserve the unit. -/
theorem chart_unrestricted (d : Datum f B ε) : LocalFit f (1379/4*ε) := by
  intro j hj
  let c := 1379/4*ε
  have e : 18 * (c / 18) = c := by ring
  have b : 0 ≤ c / 18 := by have := d.error; unfold c; positivity
  have r : ∀ (s : Finset Ray) (w : Ray → ℝ), ∑ p ∈ s, w p • matrix p = 0 →
      |∑ p ∈ s, w p * pull j f p| ≤ 18*(c/18)*∑ p ∈ s, |w p| := by
    intro s w h
    rw [e]
    have k := unrestricted_relation (I := ↥s) j d (fun p => p.val) (fun p => w p.val)
    rw [← Finset.sum_coe_sort s (fun p => w p • matrix p)] at h
    rw [← Finset.sum_coe_sort s (fun p => w p * pull j f p),
      ← Finset.sum_coe_sort s (fun p => |w p|)]
    exact k h
  obtain ⟨L,h⟩ := TightCharge.Balanced.linear_fit matrix (pull j f) b r
  letI : FiniteDimensional ℝ Hermitian :=
    FiniteDimensional.of_injective matrixModel.val matrixModel.faithful
  have inj : Function.Injective (inclusion j) := fun _ _ k =>
    Subtype.ext (hj (congrArg (fun x : sa (Mat n) => x.val) k))
  obtain ⟨φ,hφ⟩ := continuous_extension (V := Hermitian) (W := sa (Mat n)) (inclusion j) inj L
  refine ⟨φ,fun p q hq => ?_⟩
  rw [show q = push j (pole p) from Subtype.ext (Subtype.ext hq)]
  change |pull j f p - φ (inclusion j (matrix p))| ≤ c
  rw [hφ,← e]
  exact h p

theorem chart_borel (d : Datum f B ε) (hm : LocalBorel (readout f)) :
    LocalFit f (65/8*ε) := by
  intro j hj
  obtain ⟨φ,h⟩ := local_fit j hj d hm
  refine ⟨φ,fun p q hq => ?_⟩
  rw [show q = push j (pole p) from Subtype.ext (Subtype.ext hq)]
  exact h p

/-- Effective projection extension in every complex matrix size at least three.
This elementary bound depends on the size, not on the bound on the datum. -/
theorem unrestricted (hn : 3 ≤ n) (d : Datum f B ε) :
    ∃ φ : sa (Mat n) →L[ℝ] ℝ, (∀ p : Proj (Mat n),
      |f p - φ p.val| ≤ constant n (1379/4) * ε) ∧
      ‖φ‖ ≤ 2*(B + constant n (1379/4) * ε) :=
  extension hn d (by norm_num) (chart_unrestricted d)

/-- The measurable branch tests all injective three-dimensional charts. -/
theorem local_borel (hn : 3 ≤ n) (d : Datum f B ε) (hm : LocalBorel (readout f)) :
    ∃ φ : sa (Mat n) →L[ℝ] ℝ, (∀ p : Proj (Mat n),
      |f p - φ p.val| ≤ constant n (65/8) * ε) ∧
      ‖φ‖ ≤ 2*(B + constant n (65/8) * ε) :=
  extension hn d (by norm_num) (chart_borel d hm)

theorem exact_extension (hn : 3 ≤ n) (d : Datum f B 0) :
    ∃! φ : sa (Mat n) →L[ℝ] ℝ, ∀ p : Proj (Mat n), f p = φ p.val := by
  obtain ⟨φ,h,_⟩ := unrestricted hn d
  have u (p : Proj (Mat n)) : f p = φ p.val := by
    simpa [abs_nonpos_iff,sub_eq_zero] using h p
  refine ⟨φ,u,fun ψ k => ?_⟩
  have a : ‖ψ-φ‖ ≤ 2*0 := projection_norm_bound (φ := ψ-φ) (K := 0)
    (fun p => by simp [← u p,← k p])
  rw [mul_zero] at a
  exact sub_eq_zero.mp (norm_le_zero_iff.mp a)

end EMG.FinitePlane
