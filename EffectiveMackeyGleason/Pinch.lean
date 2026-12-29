import EffectiveMackeyGleason.PinchCut
import EffectiveMackeyGleason.RealizeProgram
import EffectiveMackeyGleason.FinitePlane

noncomputable section
namespace EMG.Realize
open Cascade (Route E A)
open Operator
open scoped Matrix.L2OpNorm

variable {n : ℕ} {ε c B : ℝ} {μ : Space n → ℝ} {φ : Space n →L[ℝ] ℝ}

theorem route_odd_ge_one (b : Route) : 1 ≤ E b := by
  cases b <;> norm_num [E, Cascade.rows, Final.odd, Final.rectangle, Final.tree,
    Final.binary, Final.ternary, Final.sparse]

/-- No rank or size restriction on the split is needed. -/
def cuts_of_fit (b : Route) (add : Additive μ ε) (fit : ProjectionFit μ φ c) :
    Cuts b μ (max ε c) :=
  fun _ _ _ s => physicalCut_of_fit add fit (route_odd_ge_one b) (by norm_num [A]) s

theorem pair_of_fit (ε : ℝ) (fit : ProjectionFit μ φ c) :
    PairApprox μ (max ε c) ‖φ‖ := by
  have ht : c ≤ 290 * max ε c :=
    (le_max_right ε c).trans (le_mul_of_one_le_left
      (fit.nonneg.trans (le_max_right _ _)) (by norm_num))
  intro a p
  exact ⟨φ, le_rfl, (fit p).trans ht, (fit (opposite a p)).trans ht,
    fun _ k => (fit (child a p k)).trans ht⟩

theorem even_of_fit (ε : ℝ) (fit : ProjectionFit μ φ c) :
    EvenApprox μ (max ε c) ‖φ‖ :=
  fun _ hm a p => even_of_pair (pair_of_fit ε fit) hm a p

variable {f : Proj (Space n) → ℝ} {ψ : sa (Space n) →L[ℝ] ℝ}

def asProjection (p : Point n) : Proj (Space n) :=
  ⟨hermitianPart n p.val, by
    rw [hermitian_fixed p.property.1]
    exact ⟨p.property.1, p.property.2⟩⟩

theorem readout_additive (d : Datum f B ε) :
    Additive (readout f ∘ hermitianPart n) ε := by
  intro p q hpq
  let r := combine p q hpq
  have he (a : Point n) : (asProjection a).val.val = a.val := hermitian_fixed a.property.1
  have ho : (asProjection p).val.val * (asProjection q).val.val = 0 := by rw [he, he, hpq]
  have hs : (asProjection r).val = (asProjection p).val + (asProjection q).val := by
    change hermitianPart n (p.val + q.val) = _
    exact map_add (hermitianPart n) _ _
  change |readout f (asProjection r).val - readout f (asProjection p).val -
    readout f (asProjection q).val| ≤ ε
  rw [readout_proj, readout_proj, readout_proj]
  exact d.binary _ _ _ ho hs

theorem projectionFit_readout (fit : ∀ p : Proj (Space n), |f p - ψ p.val| ≤ c) :
    ProjectionFit (readout f ∘ hermitianPart n) (ψ.comp (hermitianPart n)) c := by
  intro p
  change |readout f (asProjection p).val - ψ (asProjection p).val| ≤ c
  rw [readout_proj]
  exact fit _

/-- The supplied error may depend on the matrix dimension. In particular, this
does not turn a dimension-dependent global fit into a uniform one. -/
def matrix_cuts_of_fit (b : Route) (d : Datum f B ε)
    (fit : ∀ p : Proj (Space n), |f p - ψ p.val| ≤ c) :
    Cuts b (readout f ∘ hermitianPart n) (max ε c) :=
  cuts_of_fit b (readout_additive d) (projectionFit_readout fit)

theorem matrix_even_of_fit (ε : ℝ) (fit : ∀ p : Proj (Space n), |f p - ψ p.val| ≤ c) :
    EvenApprox (readout f ∘ hermitianPart n) (max ε c) ‖ψ.comp (hermitianPart n)‖ :=
  even_of_fit ε (projectionFit_readout fit)

end EMG.Realize
