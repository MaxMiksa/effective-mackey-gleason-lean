import EffectiveMackeyGleason.PanelTrials
import EffectiveMackeyGleason.PooledBudget

noncomputable section
namespace EMG.Panel
open EffectiveMackeyGleason.Joint
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε b c d : ℝ}

open Cascade (Point)

def Realization (b : ℝ) (S : Spectrum X) (g : X → ℝ) (ε : ℝ) :=
  ∀ (d : ℝ) (φ : X →L[ℝ] ℝ), NearOn S.proj g φ d →
    ∃ (ψ : X →L[ℝ] ℝ) (C : Center (Point S)),
      Nonempty (Program C (fun i => i.val) (fun i => g i.val - ψ i.val) b ε d)

def price (b : ℝ) := (45*b+2808+58*R7)/(1-R7)

theorem finite (data : Data S g B ε) (hb : 0 ≤ b) (s : Realization b S g ε) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (price b*ε) := by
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
  have a := recursion u data.error_nonneg hb best (add_nonneg data.bound_nonneg (norm_nonneg _)) bound
  refine ⟨φ,fun p hp => (h p hp).trans ?_⟩
  rw [price,div_mul_eq_mul_div,le_div_iff₀ (by rw [R7_exact]; norm_num),mul_comm]
  exact a

theorem rounding : 14042 < price 147 ∧ price 147 ≤ 14043 := by
  norm_num [price,R7_exact]

def Budget (b c d ε : ℝ) : Prop :=
  b*ε ≤ 147*ε ∧ b*ε+c*ε+d*ε ≤ 149*ε ∧ b*ε+d*ε ≤ 148*ε

theorem from_rectangles {F Q I : Pooled.Band X} (H : Pooled.Shared F Q I ε)
    (hf : b*ε = Pooled.cost F) (hq : c*ε = Pooled.cost Q) (hi : d*ε = Pooled.cost I) :
    Budget b c d ε := Pooled.budget H hf hq hi

theorem pooled (he : 0 ≤ ε) (pool : Budget b c d ε) :
    price b*ε + (12*c+59)*ε + (16*d+193)*ε + 29*ε + 4*ε ≤ 14356*ε := by
  have h := Pooled.weighted (s := 45/(1-R7)) (by rw [R7_exact];norm_num) pool
  calc
    _ = (45/(1-R7)*(b*ε)+12*(c*ε)+16*(d*ε)) +
        (price 147 - 147*(45/(1-R7)) + 285)*ε := by unfold price; ring
    _ ≤ _ := by linarith only [h,mul_le_mul_of_nonneg_right rounding.2 he]

end EMG.Panel
