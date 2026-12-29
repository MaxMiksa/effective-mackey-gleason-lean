import EffectiveMackeyGleason.TailFlow
import EffectiveMackeyGleason.DartRamanujan

noncomputable section
namespace EMG.Tail
open Potentials SignedRoot

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n m : ℕ}

def gap96 : ℝ := 96-2*Real.sqrt 95

theorem gap96_pos : 0 < gap96 := by
  have h : Real.sqrt 95 < 10 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold gap96
  linarith

theorem capacity96 : coefficient/gap96 < 1/32 := by
  unfold coefficient gap96
  rw [div_div]
  exact capacity

def source (s : Fin n × Ports ≃ Fin m × Bool) (e : Fin m) := (s.symm (e,true)).1
def target (s : Fin n × Ports ≃ Fin m × Bool) (e : Fin m) := (s.symm (e,false)).1

theorem expanders96 (j : ℕ) :
    ∃ m : ℕ, ∃ s : Fin (2 ^ j * (2 * 96)) × Ports ≃ Fin m × Bool,
      Gap (source s) (target s) gap96 := by
  obtain ⟨E, f, G, _, _, simple, _, upper, _, _, c, matching⟩ :=
    EMG.Network.Ramanujan.bipartite (d := 96) (by decide) j
  letI := f
  haveI : Nonempty (Fin (2 ^ j * (2 * 96))) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨s, _, hg⟩ := DartPorts.indexed_ports simple.1 matching upper
  let e : Ports ≃ Fin 96 := finProdFinEquiv
  refine ⟨Fintype.card E, (Equiv.prodCongr (Equiv.refl _) e).trans s, ?_⟩
  norm_num at hg
  exact hg

omit [NormedSpace ℝ X] in
theorem incidence (s : (Fin n × Ports) ≃ Fin m × Bool) (j : Fin m → X) (v : Fin n) :
    ∑ i, SharpCapacity.signed j (s (v, i)) = divergence (source s) (target s) j v := by
  let f := fun p : (Fin n × Ports) => if p.1 = v then SharpCapacity.signed j (s p) else 0
  calc
    _ = ∑ p, f p := by
      rw [Fintype.sum_prod_type f,Finset.sum_comm]
      simp [f]
    _ = ∑ p, f (s.symm p) := (s.symm.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [f, Fintype.sum_bool, SharpCapacity.signed, divergence, source, target, sub_eq_add_neg,
        Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp

theorem support96 [Nonempty (Fin n)] {l r : Fin m → Fin n}
    (g : Gap l r gap96) (t : SharpCapacity.Transport X) (ξ : Fin n → X →L[ℝ] ℝ) :
    radius ξ ≤ coefficient/gap96 * variation l r ξ := by
  obtain ⟨a⟩ := t ξ
  letI := a.groupY
  letI := a.groupB
  letI := a.spaceB
  letI := a.groupH
  letI := a.spaceH
  refine corner_limit (div_pos coefficient_pos gap96_pos).le ξ a.restrict a.extend
    a.down a.up a.conv ?_
  intro j
  exact dense_transfer (a.embed j) (a.iso j) (a.dense j)
    (SharpCapacity.finite_poincare g gap96_pos (a.traceData j)) _

theorem flows_of_transport (t : SharpCapacity.Transport X) : Flows X (1/32) := by
  intro N
  obtain ⟨m,s,g⟩ := expanders96 N
  have h : N < 2 ^ N := Nat.lt_two_pow_self
  refine ⟨_,h.trans_le (Nat.le_mul_of_pos_right _ (by decide : 0 < 2*96)),?_⟩
  intro f hf hz
  haveI : Nonempty (Fin (2 ^ N * (2 * 96))) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨j,a,b⟩ := Separation.flow_eta g gap96_pos (div_pos coefficient_pos gap96_pos).le
    f hz hf (support96 g t) _ (sub_pos.mpr capacity96)
  let τ : Equiv.Perm (Fin m × Bool) := Equiv.prodCongr (Equiv.refl _) (Equiv.swap false true)
  refine ⟨fun e => SharpCapacity.signed j (s e),s.trans (τ.trans s.symm),?_,?_,?_⟩
  · intro i
    rw [incidence,b]
  · intro e
    simp only [SharpCapacity.signed]
    split
    · linarith [a (s e).1]
    · rw [norm_neg]; linarith [a (s e).1]
  · intro e
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    generalize s e = p
    rcases p with ⟨k,_|_⟩ <;> simp [τ,SharpCapacity.signed]

end EMG.Tail
