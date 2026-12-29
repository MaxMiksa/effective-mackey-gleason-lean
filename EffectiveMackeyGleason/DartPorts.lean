import EffectiveMackeyGleason.Potentials

noncomputable section
namespace EMG.DartPorts

open Finset

variable {V E : Type} {d : ℕ} {l r : E → V} {c : E → Fin d}

/-- Both ends of an edge use its matching colour as their port number. -/
def port (l r : E → V) (c : E → Fin d) (a : E × Bool) : V × Fin d :=
  (if a.2 then l a.1 else r a.1, c a.1)

theorem port_bijective (distinct : ∀ e, l e ≠ r e)
    (matching : ∀ i v, ∃! e, c e = i ∧ (l e = v ∨ r e = v)) :
    Function.Bijective (port l r c) := by
  constructor
  · rintro ⟨e,b⟩ ⟨f,t⟩ h
    have hv : (if b then l e else r e) = (if t then l f else r f) :=
      congrArg Prod.fst h
    have hi : c e = c f := congrArg Prod.snd h
    have he : e = f := by
      apply (matching (c f) (if t then l f else r f)).unique
      · refine ⟨hi, ?_⟩
        rw [← hv]
        cases b <;> simp
      · exact ⟨rfl, by cases t <;> simp⟩
    subst f
    cases b <;> cases t
    · rfl
    · exact False.elim ((distinct e).symm hv)
    · exact False.elim (distinct e hv)
    · rfl
  · rintro ⟨v,i⟩
    obtain ⟨e,⟨hi,hv⟩,_⟩ := matching i v
    rcases hv with h | h
    · exact ⟨(e,true), Prod.ext h hi⟩
    · exact ⟨(e,false), Prod.ext h hi⟩

variable [Fintype V] [Fintype E]

/-- Counting the two ends once each gives the diagonal term of the Laplacian. -/
theorem port_sum (h : Function.Bijective (port l r c)) (f : V → ℝ) :
    (∑ e, (f (l e) + f (r e))) = d * ∑ v, f v := by
  have eq := (Equiv.ofBijective _ h).sum_comp (fun p => f p.1)
  change (∑ a, f (port l r c a).1) = ∑ p : V × Fin d, f p.1 at eq
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, port, mul_sum, add_comm] using eq

theorem port_energy (h : Function.Bijective (port l r c)) (z : V → ℝ) :
    (∑ e, (z (l e) - z (r e)) ^ 2) =
      d * (∑ v, z v ^ 2) - 2 * ∑ e, z (l e) * z (r e) := by
  rw [← port_sum h (fun v => z v ^ 2), mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  ring

/-- Removing the constant mode leaves every edge difference unchanged. -/
theorem gap_of_centered [Nonempty V] {k : ℝ}
    (bound : ∀ z : V → ℝ, ∑ v, z v = 0 →
      k * ∑ v, z v ^ 2 ≤ ∑ e, (z (l e) - z (r e)) ^ 2) :
    Potentials.Gap l r k := by
  intro y
  let a := (∑ v, y v) / Fintype.card V
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have ha : (Fintype.card V : ℝ) * a = ∑ v, y v := mul_div_cancel₀ _ hn
  have hz : ∑ v, (y v - a) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ha, sub_self]
  have variance : ∑ v, (y v - a) ^ 2 =
      (∑ v, y v ^ 2) - (∑ v, y v) ^ 2 / Fintype.card V := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul]
    unfold a
    field_simp
    ring
  rw [← variance]
  simpa only [sub_sub_sub_cancel_right] using bound (fun v => y v - a) hz

/-- A one-sided adjacency estimate suffices, including for bipartite graphs. -/
theorem gap_of_adjacency [Nonempty V] (h : Function.Bijective (port l r c))
    (upper : ∀ z : V → ℝ, ∑ v, z v = 0 →
      2 * ∑ e, z (l e) * z (r e) ≤
        2 * Real.sqrt (d - 1 : ℝ) * ∑ v, ‖z v‖ ^ 2) :
    Potentials.Gap l r (d - 2 * Real.sqrt (d - 1 : ℝ)) := by
  apply gap_of_centered
  intro z hz
  rw [port_energy h, sub_mul]
  apply sub_le_sub_left
  simpa only [Real.norm_eq_abs, sq_abs] using upper z hz

theorem gap_reindex {I : Type} [Fintype I] {k : ℝ}
    (e : I ≃ E) (h : Potentials.Gap l r k) :
    Potentials.Gap (l ∘ e) (r ∘ e) k := by
  intro y
  exact (h y).trans_eq (e.sum_comp (fun i => (y (l i) - y (r i)) ^ 2)).symm

/-- Relabelling the edges preserves orientation and the matching colour
at both ends, as well as the full scalar inequality. -/
theorem indexed_ports [Nonempty V] (distinct : ∀ e, l e ≠ r e)
    (matching : ∀ i v, ∃! e, c e = i ∧ (l e = v ∨ r e = v))
    (upper : ∀ z : V → ℝ, ∑ v, z v = 0 →
      2 * ∑ e, z (l e) * z (r e) ≤
        2 * Real.sqrt (d - 1 : ℝ) * ∑ v, ‖z v‖ ^ 2) :
    ∃ s : V × Fin d ≃ Fin (Fintype.card E) × Bool,
      (∀ e b, s.symm (e,b) = port l r c ((Fintype.equivFin E).symm e,b)) ∧
      Potentials.Gap (fun e => (s.symm (e,true)).1) (fun e => (s.symm (e,false)).1)
        (d - 2 * Real.sqrt (d - 1 : ℝ)) := by
  have h := port_bijective distinct matching
  let e := (Fintype.equivFin E).symm
  let t := (Equiv.prodCongr e (Equiv.refl Bool)).trans (Equiv.ofBijective _ h)
  exact ⟨t.symm, fun _ _ => rfl, gap_reindex e (gap_of_adjacency h upper)⟩

end EMG.DartPorts
