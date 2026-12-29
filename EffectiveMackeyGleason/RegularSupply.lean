import EffectiveMackeyGleason.RegularSupplyMatrix
import EffectiveMackeyGleason.RegularGraph
import EffectiveMackeyGleason.NetworkRamanujan

/-! Seven-regular bipartite graphs and integral routing. -/

noncomputable section
namespace EMG.RegularGraph

open Finset

/-- Each side has exactly seven times a power of two vertices. The matrix
counts edges without regard to the orientation of the graph. -/
theorem seven_regular (m : ℕ) :
    ∃ w : Fin (2 ^ m * 7) → Fin (2 ^ m * 7) → ℕ,
      Regular w 7 ∧ (∀ i j, w i j ≤ 1) ∧ Gap w := by
  obtain ⟨E,f,G,p,reg,simple,bal,spec,_⟩ :=
    Network.Ramanujan.bipartite (by decide : 3 ≤ 7) m
  letI := f
  obtain ⟨b⟩ := bipartiteIndex_exists G.src G.dst p.side p.unit p.opposite bal.1 bal.2
  have hw : Regular b.weight 7 := by
    apply b.degrees
    intro v
    refine Eq.trans ?_ (reg v)
    rw [card_eq_sum_ones,Network.Expanders.incident,sum_filter,
      Fintype.sum_sum_type,sum_add_distrib]
    rfl
  refine ⟨b.weight,hw,b.simple simple.2,gap_of_adjacency hw (b.upper ?_)⟩
  intro z hz
  simpa only [Nat.cast_ofNat,show (7 : ℝ) - 1 = 6 by norm_num] using spec z hz

/-- Arbitrarily large balanced graphs with Laplacian gap at least
seven minus twice the square root of six. -/
theorem mss : MSS := by
  intro N
  obtain ⟨w,reg,_,gap⟩ := seven_regular N
  have lt : N < 2 ^ N := N.lt_two_pow_self
  exact ⟨_,lt.trans_le (Nat.le_mul_of_pos_right _ (by decide : 0 < 7)),w,reg,gap⟩

theorem unbounded_routing (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Nonempty (Routing n) :=
  routing_family mss N

end EMG.RegularGraph
