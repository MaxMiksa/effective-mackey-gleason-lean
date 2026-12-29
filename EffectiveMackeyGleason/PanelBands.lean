import EffectiveMackeyGleason.PanelEstimate
import EffectiveMackeyGleason.PanelLocal
import EffectiveMackeyGleason.FinalBands

noncomputable section
namespace EMG.Panel
open EffectiveMackeyGleason.Joint
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε b c d : ℝ}

open Sharp (Band part restrict)
open SharedCosts
variable {realCase mode : Bool}

def latitude (realCase mode : Bool) : ℝ :=
  if realCase then latitudeFour mode + 19 else latitudeThree mode

def amount (realCase mode : Bool) := symmetricThree mode + 3*(18+latitude realCase mode) + 14356

theorem amounts :
    amount false false = 17884 ∧ amount false true = 16028 ∧
    amount true false = 18670 ∧ amount true true = 16502 := by
  norm_num [amount,latitude,symmetricThree,rank,latitudeThree,latitudeFour]

/-- The three rectangle budgets come from the same family of admissible
joins. In particular the three individual maxima cannot be used independently. -/
structure Bands (realCase mode : Bool) (S : Spectrum X) (g : X → ℝ) (ε : ℝ) where
  comm : Band S
  lo : Band S
  mid : Band S
  fin : Band S
  inf : Band S
  cut : ∀ p, S.proj p → Cut S [part comm p,part lo p,part mid p,part fin p,part inf p]
  split : ∀ p, S.proj p → part comm p+part lo p+part mid p+part fin p+part inf p = p
  refine : Fields.Refinable comm.spec
  sums : Charges.OrthogonalSums comm.spec
  F : Pooled.Band.{u,u} X
  Q : Pooled.Band.{u,u} X
  I : Pooled.Band.{u,u} X
  shared : Pooled.Shared F Q I ε
  f : ℝ
  q : ℝ
  i : ℝ
  nonneg : 0 ≤ f
  largeCost : f*ε = Pooled.cost F
  fourCost : q*ε = Pooled.cost Q
  infiniteCost : i*ε = Pooled.cost I
  chart : Chart lo.spec.proj (fun p => g p.val) mode (latitude realCase mode) ε
  peel : Peeling.Band mid.spec (fun p => g p.val) 3 q (2*q+8) ε
  large : Realization f fin.spec (fun p => g p.val) ε
  proper : Proper inf.spec (fun p => g p.val) i ε

theorem global_fit
    (data : Data S g B ε) (h : Bands realCase mode S g ε) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (amount realCase mode*ε) := by
  obtain ⟨a,ha⟩ := TightCharge.fit h.refine h.sums (restrict h.comm data)
  obtain ⟨c,hc⟩ := three_fit h.chart
  obtain ⟨d,hd⟩ := four_fit h.peel
  obtain ⟨e,he⟩ := finite (restrict h.fin data) h.nonneg h.large
  obtain ⟨k,hk⟩ := infinite (restrict h.inf data) h.proper
  have cap := pooled data.error_nonneg
    (from_rectangles h.shared h.largeCost h.fourCost h.infiniteCost)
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
  simp only [φ,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,amount]
  exact abs_le.mpr ⟨by linarith only [cap,(abs_le.mp z).1,a'.1,c'.1,d'.1,e'.1,k'.1],
    by linarith only [cap,(abs_le.mp z).2,a'.2,c'.2,d'.2,e'.2,k'.2]⟩

theorem theorem_of_bands
    (data : Data S g B ε) (h : Bands realCase mode S g ε) :
    Sharp.Conclusion S g B ε (amount realCase mode) (8*amount realCase mode) := by
  obtain ⟨φ,fit⟩ := global_fit data h
  have pos : 0 ≤ amount realCase mode := by
    cases realCase <;> cases mode <;> norm_num [amounts.1,amounts.2.1,amounts.2.2.1,amounts.2.2.2]
  have a := Final.spectral data pos φ fit
  exact ⟨⟨φ,fit,a.1⟩,a.2⟩

theorem complex_unrestricted
    (data : Data S g B ε) (h : Bands false false S g ε) :
    Sharp.Conclusion S g B ε 17884 143072 := by
  have a := theorem_of_bands data h
  norm_num [amounts.1] at a
  exact a

theorem complex_local_borel
    (data : Data S g B ε) (h : Bands false true S g ε) :
    Sharp.Conclusion S g B ε 16028 128224 := by
  have a := theorem_of_bands data h
  norm_num [amounts.2.1] at a
  exact a

theorem real_unrestricted
    (data : Data S g B ε) (h : Bands true false S g ε) :
    Sharp.Conclusion S g B ε 18670 149360 := by
  have a := theorem_of_bands data h
  norm_num [amounts.2.2.1] at a
  exact a

theorem real_local_borel
    (data : Data S g B ε) (h : Bands true true S g ε) :
    Sharp.Conclusion S g B ε 16502 132016 := by
  have a := theorem_of_bands data h
  norm_num [amounts.2.2.2] at a
  exact a

end EMG.Panel
