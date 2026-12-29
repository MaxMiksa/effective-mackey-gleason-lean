import EffectiveMackeyGleason.DartPorts
import EffectiveMackeyGleason.NetworkRamanujan
import EffectiveMackeyGleason.SharpCapacity

noncomputable section
namespace EMG.SharpCapacity

/-- The unnormalised Laplacian constant at degree twenty-four. -/
theorem gap_eq_ramanujan : gap = 24 - 2 * Real.sqrt (24 - 1) := by
  unfold gap
  norm_num
  ring

/-- Each lift supplies a port labelling with the scalar variance bound. -/
theorem ramanujan_ports (j : ℕ) :
    ∃ m : ℕ, ∃ s : Dart (2 ^ j * (2 * 24)) ≃ Fin m × Bool,
      Potentials.Gap (tail s) (head s) gap := by
  obtain ⟨E, f, G, _, _, simple, _, upper, _, _, c, matching⟩ :=
    EMG.Network.Ramanujan.bipartite (d := 24) (by decide) j
  letI := f
  haveI : Nonempty (Fin (2 ^ j * (2 * 24))) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨s, _, hg⟩ := DartPorts.indexed_ports simple.1 matching upper
  refine ⟨Fintype.card E, s, ?_⟩
  rw [gap_eq_ramanujan]
  simpa only [Nat.cast_ofNat, tail, head] using hg

/-- Arbitrarily large graphs with the required directed incidence pairing. -/
theorem expanders : Expanders := by
  intro N
  obtain ⟨m, s, hg⟩ := ramanujan_ports N
  have h : N < 2 ^ N := Nat.lt_two_pow_self
  exact ⟨_, m, h.trans_le (Nat.le_mul_of_pos_right _ (by decide : 0 < 2 * 24)), s, hg⟩

/-- The transport input alone now gives the sharp linearisation bound. -/
theorem linearization_of_transport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : Transport X) : Kzero X kappa :=
  linearization expanders t

end EMG.SharpCapacity
