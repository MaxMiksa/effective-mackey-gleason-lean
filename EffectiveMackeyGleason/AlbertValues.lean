import EffectiveMackeyGleason.AlbertDigits

/-! A single comparison function for all the real and complex charts.
Only its values on the diagonal and individual slots are used. -/

noncomputable section
namespace EMG.Jordan.Albert

variable {Y O : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [ProperSpace O] [MulOneClass O] [StarMul O]

theorem zeroLayers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → ℝ} {Q : Set E} {r : ℝ} (hr : 0 ≤ r) : Jordan.Layers μ Q 0 0 r :=
  subset_closure ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simpa,by simp⟩

theorem comparisonFunction (A : Composition O) (h : Extreme Y)
    {μ : FieldSpace Y O → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ p ∈ projections, |μ p| ≤ B) :
    ∃ F : FieldSpace Y O → ℝ,
      (∀ p ∈ projections, Jordan.Layers μ bits (diagonal p) (F (diagonal p)) 1) ∧
      ∀ i x, Jordan.Layers μ (ray i x) (slot i x) (F (slot i x)) (2*‖x‖) := by
  classical
  have d (a : D Y) : ∃ v : ℝ, (a = 0 → v = 0) ∧
      ((∀ i t, a i t ∈ Set.Icc (0:ℝ) 1) → Jordan.Layers μ bits (a,0) v 1) := by
    by_cases ha : a = 0
    · subst a
      exact ⟨0,fun _ => rfl,fun _ => zeroLayers zero_le_one⟩
    by_cases b : ∀ i t, a i t ∈ Set.Icc (0:ℝ) 1
    · obtain ⟨v,hv⟩ := layerValue hb (fun p hp => bound p (bits_subset A hp))
        (diagonalBudget h (z := (a,0)) ⟨rfl,b⟩)
      exact ⟨v,fun he => (ha he).elim,fun _ => hv⟩
    · exact ⟨0,fun _ => rfl,fun he => (b he).elim⟩
  have s (i : Fin 3) (x : C(Y,O)) : ∃ v : ℝ, (x = 0 → v = 0) ∧
      Jordan.Layers μ (ray i x) (slot i x) v (2*‖x‖) := by
    by_cases hx : x = 0
    · subst x
      rw [map_zero]
      exact ⟨0,fun _ => rfl,zeroLayers (by positivity)⟩
    have b : ∀ p ∈ ray i x, |μ p| ≤ B := by
      rintro _ ⟨u,hu,_,rfl⟩
      exact bound _ (corner_mem A i hu)
    obtain ⟨v,hv⟩ := layerValue hb b (signedBudget h 1 A.unit i x)
    exact ⟨v,fun he => (hx he).elim,hv⟩
  choose f fz fd using d
  choose g gz gs using s
  have z (i : Fin 3) : g i 0 = 0 := gz i 0 rfl
  refine ⟨fun p => f p.1 + ∑ i, g i (p.2 i),fun p hp => ?_,fun i x => ?_⟩
  · change Jordan.Layers μ bits (p.1,0) (f p.1 + ∑ i, g i 0) 1
    simp only [z,Finset.sum_const_zero,add_zero]
    exact fd p.1 (positiveDiag hp)
  · change Jordan.Layers μ _ _ (f 0 + ∑ j, g j ((slot i x).2 j)) _
    rw [fz 0 rfl,zero_add,Finset.sum_eq_single i]
    · simpa [slot_apply] using gs i x
    · intro j _ hji
      simp [slot_apply,hji,z]
    · simp

end EMG.Jordan.Albert
