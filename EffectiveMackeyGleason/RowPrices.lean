import EffectiveMackeyGleason.OrthogonalRows
import EffectiveMackeyGleason.SharpCapacity
import EffectiveMackeyGleason.SharpBounds

noncomputable section
namespace EMG.Sharp
open Case OrthogonalRows

def planePrice : Case → ℝ
  | complexFree => 150
  | complexBorel => 6
  | realFree => 163.3
  | realBorel => 6.7

def drift : Case → ℝ
  | complexFree | realFree => 0.655
  | complexBorel | realBorel => 0.49

theorem row_certificate (i : Case) :
    radius (drift i) < 1 ∧ rowCost (planePrice i) (drift i) ≤ (bill i).row := by
  cases i
  · exact OrthogonalRows.complexU
  · exact OrthogonalRows.complexB
  · exact OrthogonalRows.realU
  · exact OrthogonalRows.realB

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]
  [CompleteSpace A] [NormOneClass A] [CStarRing A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

theorem row_from_copies {I : Type*} (i : Case) {μ G : A → ℝ} {e f : A} {ε C : ℝ}
    (he : star e = e) (ee : e * e = e) (ff : f * f = f) (orth : f * e = 0)
    (en : ‖e‖ ≤ 1) (fn : ‖f‖ ≤ 1)
    (copies : ∀ w : Fin 2 → A, (∀ j, e * w j = w j) → (∀ j, w j * e = 0) →
      (∀ j, w j * f = w j) →
      ∃ v : Fin 2 → A, (∀ j k, gram v v j k = if j = k then e else 0) ∧
        (∀ j k, gram w v j k = 0) ∧ ∀ j, v j * e = 0)
    (left : ∀ u : A, u * star u = e → e * u = u)
    (values : ∀ u : A, u * e = 0 → u * star u = e → G u = 2 * J μ e u)
    (test : ScalarTest μ e (planePrice i) ε)
    (charts : OrthogonalRows.Charts I G e (planePrice i) (drift i) ε)
    (hε : 0 ≤ ε) (hg : Homog G) (hc : 0 ≤ C) (growth : Growth G C)
    (graphs : SharpCapacity.Expanders) (transport : SharpCapacity.Transport A) :
    ∃ L : A →L[ℝ] ℝ, Growth (fun x => G (e*x*f) - L x) (large i * ε) := by
  obtain ⟨hr,price⟩ := row_certificate i
  have ht : 0 ≤ drift i := by cases i <;> norm_num [drift]
  exact rectangle_fit (completion_of_copies he ee copies)
    (plane_of_scalar he ee left values test) (center_of_charts ht hr charts)
    (by cases i <;> norm_num [planePrice]) ht hr hε hg
    (by cases i <;> norm_num [bill]) price ee ff orth en fn hc growth
    (SharpCapacity.linearization_decimal graphs transport)

end EMG.Sharp
