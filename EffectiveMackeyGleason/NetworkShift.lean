import EffectiveMackeyGleason.NetworkExpanders

open Finset
noncomputable section
namespace EMG.Network.Effects
open Center Expanders

variable {V I : Type}

/-- Signs for an arbitrary orientation of a bipartite graph. -/
structure Coloring (G : Graph V I) where
  side : V → ℝ
  unit : ∀ v, |side v| = 1
  opposite : ∀ i, side (G.src i) = -side (G.dst i)

end EMG.Network.Effects
