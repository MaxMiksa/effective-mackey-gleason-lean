import EffectiveMackeyGleason.DartRamanujan
import EffectiveMackeyGleason.BandElimination
import EffectiveMackeyGleason.SharpMain
import EffectiveMackeyGleason.InfiniteFit
import EffectiveMackeyGleason.PeelingBands
import EffectiveMackeyGleason.TightCharge

noncomputable section
namespace EMG.Final
open Mode
open Sharp (Band part restrict)
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ} {r : Bool} {b : Mode}

/-- Local inputs on the five disjoint central bands. No bound on the
uniform distance of the data to the dual is part of this structure. -/
structure Bands (r : Bool) (b : Mode) (S : Spectrum X) (g : X → ℝ) (ε : ℝ) where
  comm : Band S
  lo : Band S
  mid : Band S
  fin : Band S
  inf : Band S
  cut : ∀ p, S.proj p → Cut S [part comm p,part lo p,part mid p,part fin p,part inf p]
  split : ∀ p, S.proj p → part comm p+part lo p+part mid p+part fin p+part inf p = p
  refine : Fields.Refinable comm.spec
  sums : Charges.OrthogonalSums comm.spec
  peelU : Peeling.Band lo.spec (fun p => g p.val) 3
    (position r b) (2*(4+two r b)) ε
  peelV : Peeling.Band mid.spec (fun p => g p.val) 5 rectangle (regroup+2) ε
  large : Cascade.Realization .seven fin.spec (fun p => g p.val) ε
  Z : Type u
  [groupZ : NormedAddCommGroup Z]
  [spaceZ : NormedSpace ℝ Z]
  density : SharpCapacity.Transport Z
  infinitePart : InfiniteFit.Geometry inf.spec Z

theorem spectral {C : ℝ} (data : Data S g B ε) (hC : 0 ≤ C)
    (φ : X →L[ℝ] ℝ) (h : Fits S g φ (C*ε)) :
    ‖φ‖ ≤ 2*(B+C*ε) ∧ MaxBound (lift S g) (8*C*ε) := by
  have hp := mul_nonneg hC data.error_nonneg
  refine ⟨fit_norm data hp h,?_⟩
  intro x y
  have a (z) := abs_le.mp (spectral_transfer data φ hp z
    (fun n => h _ (S.is_digit z n)) (fun n => h _ (S.is_digit (-z) n)))
  have u := a (x+y)
  rw [map_add] at u
  have l := mul_le_mul_of_nonneg_left (le_max_left ‖x‖ ‖y‖) hp
  have r := mul_le_mul_of_nonneg_left (le_max_right ‖x‖ ‖y‖) hp
  have n := mul_le_mul_of_nonneg_left (norm_add_le x y) hp
  unfold defect
  exact abs_le.mpr ⟨by linarith only [u.1,(a x).2,(a y).2,l,r,n],
    by linarith only [u.2,(a x).1,(a y).1,l,r,n]⟩

theorem global_fit
    (data : Data S g B ε) (h : Bands r b S g ε) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (total r b*ε) := by
  obtain ⟨a,ha⟩ := TightCharge.fit h.refine h.sums (restrict h.comm data)
  obtain ⟨c,hc⟩ := Peeling.low h.peelU
  obtain ⟨d,hd⟩ := Peeling.middle h.peelV
  obtain ⟨e,he⟩ := Cascade.seven_rounds (restrict h.fin data) h.large
  letI := h.groupZ
  letI := h.spaceZ
  obtain ⟨k,hk⟩ := InfiniteFit.infinite SharpCapacity.expanders h.density (restrict h.inf data) h.infinitePart
  let φ := a.comp h.comm.retr+c.comp h.lo.retr+d.comp h.mid.retr+e.comp h.fin.retr+k.comp h.inf.retr
  refine ⟨φ,fun p hp => ?_⟩
  have z := (reassemble data (h.cut p hp)).2
  simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,add_zero,List.length_cons,
    List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,← add_assoc,h.split p hp] at z
  have a' := abs_le.mp (ha _ (h.comm.image p hp))
  have c' := abs_le.mp (hc _ (h.lo.image p hp))
  have d' := abs_le.mp (hd _ (h.mid.image p hp))
  have e' := abs_le.mp (he _ (h.fin.image p hp))
  have k' := abs_le.mp (hk _ (h.inf.image p hp))
  unfold part at z
  obtain ⟨_,_,_,_,_,_,a0,a1⟩ := row_costs
  simp only [φ,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,total,a1]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp z).1,a'.1,c'.1,d'.1,e'.1,k'.1],
    by linarith only [(abs_le.mp z).2,a'.2,c'.2,d'.2,e'.2,k'.2]⟩

theorem theorem_of_bands
    (data : Data S g B ε) (h : Bands r b S g ε) :
    Sharp.Conclusion S g B ε (total r b) (8*total r b) := by
  obtain ⟨φ,fit⟩ := global_fit data h
  have pos : 0 ≤ total r b := by
    cases r <;> cases b <;> norm_num [combined.1,combined.2.1,combined.2.2.1,combined.2.2.2]
  have a := spectral data pos φ fit
  exact ⟨⟨φ,fit,a.1⟩,a.2⟩

theorem complex_unrestricted
    (data : Data S g B ε) (h : Bands false unrestricted S g ε) :
    Sharp.Conclusion S g B ε 84049 672392 := by
  have a := theorem_of_bands data h
  norm_num [combined.1] at a
  exact a

theorem complex_local_borel
    (data : Data S g B ε) (h : Bands false localBorel S g ε) :
    Sharp.Conclusion S g B ε 57451 459608 := by
  have a := theorem_of_bands data h
  norm_num [combined.2.1] at a
  exact a

theorem real_unrestricted
    (data : Data S g B ε) (h : Bands true unrestricted S g ε) :
    Sharp.Conclusion S g B ε 161215 1289720 := by
  have a := theorem_of_bands data h
  norm_num [combined.2.2.1] at a
  exact a

theorem real_local_borel
    (data : Data S g B ε) (h : Bands true localBorel S g ε) :
    Sharp.Conclusion S g B ε 68875 551000 := by
  have a := theorem_of_bands data h
  norm_num [combined.2.2.2] at a
  exact a

end EMG.Final
