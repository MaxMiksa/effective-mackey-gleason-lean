import EffectiveMackeyGleason.Pinch
import EffectiveMackeyGleason.RealizeFinite

noncomputable section
namespace EMG.Realize
open Cascade (Route)
open scoped Matrix.L2OpNorm

variable {n : ℕ} {M : Operator.Model (Space n)} {g : Operator.sa (Space n) → ℝ}
  {ψ : Operator.sa (Space n) →L[ℝ] ℝ} {B ε c : ℝ}

theorem projectionFit_of_fits (fit : Fits M.spectral g ψ c) :
    ProjectionFit (g ∘ hermitianPart n) (ψ.comp (hermitianPart n)) c := by
  intro p
  exact fit _ ((matrixCoordinates M).inverse p).property

def cuts_of_matrix_fits (b : Route) (data : Data M.spectral g B ε)
    (fit : Fits M.spectral g ψ c) :
    Cuts b (g ∘ hermitianPart n) (max ε c) :=
  cuts_of_fit b (matrix_add data) (projectionFit_of_fits fit)

theorem even_of_matrix_fits (ε : ℝ) (fit : Fits M.spectral g ψ c) :
    EvenApprox (g ∘ hermitianPart n) (max ε c) ‖ψ.comp (hermitianPart n)‖ :=
  even_of_fit ε (projectionFit_of_fits fit)

/-- All three inputs use the same enlarged noise. This is a consequence of a
given global fit, not a proof of a dimension-independent fitting estimate. -/
theorem matrix_inputs_of_fit (b : Route) (data : Data M.spectral g B ε)
    (fit : Fits M.spectral g ψ c) :
    Data M.spectral g B (max ε c) ∧
    Nonempty (Cuts b (g ∘ hermitianPart n) (max ε c)) ∧
    EvenApprox (g ∘ hermitianPart n) (max ε c) ‖ψ.comp (hermitianPart n)‖ ∧
    0 ≤ ‖ψ.comp (hermitianPart n)‖ := by
  refine ⟨?_, ⟨cuts_of_matrix_fits b data fit⟩, even_of_matrix_fits ε fit, norm_nonneg _⟩
  exact ⟨data.bound_nonneg, data.error_nonneg.trans (le_max_left _ _), data.zero, data.bound,
    fun p q hp hq h => (data.add p q hp hq h).trans (le_max_left _ _)⟩

end EMG.Realize
