import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter Topology
noncomputable section
namespace EMG.Network.Center

variable {V E : Type*} [Fintype V] [Fintype E]
structure Graph (V E : Type*) where
  src : E → V
  dst : E → V

variable (G : Graph V E)

def Gap (H : Type*) [NormedAddCommGroup H] (k : ℝ) : Prop :=
  ∀ z : V → H, ∑ v, z v = 0 →
    k * ∑ v, ‖z v‖ ^ 2 ≤ ∑ e, ‖z (G.src e) - z (G.dst e)‖ ^ 2

end EMG.Network.Center
