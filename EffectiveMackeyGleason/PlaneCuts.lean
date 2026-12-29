import EffectiveMackeyGleason.Pinch
import EffectiveMackeyGleason.PlaneTheorem

noncomputable section
namespace EMG.Realize
open Operator
open Cascade (Route E A)
open scoped Matrix.L2OpNorm
variable {n : ℕ} {f : Proj (Space n) → ℝ} {ε B c η : ℝ}
  {μ : Space n → ℝ} {φ : Space n →L[ℝ] ℝ}

theorem route_margin (b : Route) : 290 ≤ E b := by
  cases b <;> norm_num [E, Cascade.rows, Final.odd, Final.rectangle, Final.tree,
    Final.binary, Final.ternary, Final.sparse]

theorem scale_inputs (add : Additive μ ε) (fit : ProjectionFit μ φ c)
    (he : ε ≤ η) (hc : c ≤ 290*η) :
    (∀ b, Nonempty (Cuts b μ η)) ∧ EvenApprox μ η ‖φ‖ := by
  have hη : 0 ≤ η := by linarith only [hc,fit.nonneg]
  constructor
  · intro b
    have t := hc.trans (mul_le_mul_of_nonneg_right (route_margin b) hη)
    refine ⟨fun p q r s =>
      ⟨⟨BlockPoint p r, ⟨inside_zero r, by simp⟩,
        blockPieces add he s, blockMean p, blockOdd p φ, flipAt p,
        ?_, ?_⟩, fun _ hx => block_recover s hx, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    · intro x hx
      exact (blockOdd_bound fit s hx).trans t
    · intro x hx δ hδ
      obtain ⟨G,ha,hb⟩ := blockGrid_exists fit s hx δ hδ
      exact ⟨G,ha,hb.trans (by unfold A;linarith)⟩
  · have pair : PairApprox μ η ‖φ‖ := by
      intro a p
      exact ⟨φ,le_rfl,(fit p).trans hc,(fit (opposite a p)).trans hc,
        fun _ k => (fit (child a p k)).trans hc⟩
    exact fun _ hm a p => even_of_pair pair hm a p

def Compatible (f : Proj (Space n) → ℝ) (η : ℝ) : Prop :=
  (∀ b, Nonempty (Cuts b (readout f ∘ hermitianPart n) η)) ∧
    ∃ L, 0 ≤ L ∧ EvenApprox (readout f ∘ hermitianPart n) η L

theorem compatible_of_fit (d : Datum f B ε) {ψ : sa (Space n) →L[ℝ] ℝ}
    (fit : ∀ p : Proj (Space n), |f p - ψ p.val| ≤ c) :
    Compatible f (max ε (c/290)) := by
  obtain ⟨h,k⟩ := scale_inputs (readout_additive d) (projectionFit_readout fit)
    (le_max_left ε (c/290)) (by linarith only [le_max_right ε (c/290)])
  exact ⟨h,_,norm_nonneg _,k⟩

theorem cuts_unrestricted (hn : 3 ≤ n) (d : Datum f B ε) :
    Compatible f (max ε (FinitePlane.constant n (1379/4)*ε/290)) := by
  obtain ⟨_,fit,_⟩ := FinitePlane.unrestricted hn d
  exact compatible_of_fit d fit

theorem cuts_local_borel (hn : 3 ≤ n) (d : Datum f B ε) (hm : LocalBorel (readout f)) :
    Compatible f (max ε (FinitePlane.constant n (65/8)*ε/290)) := by
  obtain ⟨_,fit,_⟩ := FinitePlane.local_borel hn d hm
  exact compatible_of_fit d fit

end EMG.Realize
