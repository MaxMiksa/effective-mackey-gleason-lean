import EffectiveMackeyGleason.UniformTrials

noncomputable section
namespace EMG.Cascade
open Route Final
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

abbrev Point (S : Spectrum X) := {x // S.proj x}

/-- The shift can minimize oscillation rather than absolute distance.
It is paid for exactly once, outside the elimination argument. -/
def Realization (b : Route) (S : Spectrum X) (g : X → ℝ) (ε : ℝ) :=
  ∀ (d : ℝ) (φ : X →L[ℝ] ℝ), NearOn S.proj g φ d →
    ∃ (ψ : X →L[ℝ] ℝ) (C : Center b (Point S)),
      Nonempty (Program C (fun i => i.val) (fun i => g i.val - ψ i.val) ε d)

theorem eliminate (b : Route) (data : Data S g B ε) (s : Realization b S g ε) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (cost b*ε) := by
  obtain ⟨φ,d,h,m⟩ := Fields.best_exists data
  obtain ⟨ψ,C,⟨u⟩⟩ := s d φ h
  have best : Sync.Lower (fun i : Point S => i.val) (fun i => g i.val - ψ i.val) d := by
    intro L k hl
    apply m (ψ+L)
    intro p hp
    simpa only [ContinuousLinearMap.add_apply,sub_add_eq_sub_sub] using hl ⟨p,hp⟩
  have bound (i : Point S) : |g i.val - ψ i.val| ≤ B+‖ψ‖ := by
    apply (abs_sub _ _).trans
    refine add_le_add (data.bound _ i.property) ?_
    have t := ψ.le_opNorm i.val
    rw [Real.norm_eq_abs] at t
    exact t.trans (mul_le_of_le_one_right (norm_nonneg _) (S.unit i.property))
  have a := absorption u data.error_nonneg best (add_nonneg data.bound_nonneg (norm_nonneg _)) bound
  exact ⟨φ,fun p hp => (h p hp).trans a⟩

theorem seven_cost : cost seven = price 7 := by
  rw [cost,seven_factor]
  norm_num [depth,priceStep,priceEnd,E,A,rows,price,Final.step,
    row_costs.2.2.2.1,row_costs.2.2.1,Final.terminal]

theorem seven_rounds (data : Data S g B ε) (s : Realization seven S g ε) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (42567*ε) := by
  obtain ⟨φ,h⟩ := eliminate seven data s
  rw [seven_cost] at h
  exact ⟨φ,fun p hp => (h p hp).trans (mul_le_mul_of_nonneg_right ceiling.2.1 data.error_nonneg)⟩

theorem one_round (data : Data S g B ε) (s : Realization pureLarge S g ε) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (cost pureLarge*ε) :=
  eliminate pureLarge data s

theorem four_rounds (data : Data S g B ε) (s : Realization joint S g ε) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (cost joint*ε) :=
  eliminate joint data s

end EMG.Cascade
