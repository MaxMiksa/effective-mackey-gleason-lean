import EffectiveMackeyGleason.Dixmier
import EffectiveMackeyGleason.SpectralLaw

noncomputable section
namespace EMG.TracialCut
open Operator Averaging Finset Compression MeasureTheory
variable {A I : Type*} [CStarAlgebra A] {T : State A} {δ : ℝ}

/-- Spectral measures on normalized corners. The rank clauses concern only
the support of a compression and its complement, not any mesh or entropy. -/
structure Laws (T : State A) where
  law : A → A → Measure ℝ
  probability : ∀ e p, IsProbabilityMeasure (law e p)
  support : ∀ e p, Projection e → Projection p → 1/3 ≤ T.t e →
    ∀ᵐ x ∂law e p, x ∈ Set.Icc (0:ℝ) 1
  rank : ∀ e p, Projection e → Projection p → 1/3 ≤ T.t e →
    T.t e * (law e p).real (Set.Ioi 0) ≤ T.t p
  corank : ∀ e p, Projection e → Projection p → 1/3 ≤ T.t e →
    T.t e * (law e p).real (Set.Iio 1) ≤ T.t (1-p)
  first : ∀ e p, Projection e → Projection p → 1/3 ≤ T.t e →
    T.t e * (∫ x, x ∂law e p) = T.t (e*p*e)
  second : ∀ e p, Projection e → Projection p → 1/3 ≤ T.t e →
    T.t e * (∫ x, x^2 ∂law e p) = T.t ((e*p*e)^2)

def sides (e : A) (b : Bool) := if b then e else 1-e

theorem sides_proj {e : A} (he : Projection e) (b : Bool) : Projection (sides e b) := by
  cases b
  · exact complement he
  · exact he

theorem sides_mass (dim : Dimension T δ) {e : A} (t : T.t e = δ) (b : Bool) :
    1/3 ≤ T.t (sides e b) ∧ T.t (sides e b) ≤ 2/3 := by
  cases b
  · change 1/3 ≤ T.t (1-e) ∧ T.t (1-e) ≤ 2/3
    rw [map_sub,dim.unit,t]
    constructor <;> linarith [dim.range.1,dim.range.2]
  · change 1/3 ≤ T.t e ∧ T.t e ≤ 2/3
    rw [t]
    exact ⟨dim.range.1,by linarith [dim.range.2]⟩

theorem two_corners (dim : Dimension T δ) (L : Laws T) {e p : A}
    (he : Projection e) (t : T.t e = δ) (hp : Projection p) :
    FactorSpectralData (fun b => T.t (sides e b)) (fun b => L.law (sides e b) p)
      (T.t p) (energy T e p) := by
  let g := sides e
  have h := sides_proj he
  have l := fun b => (sides_mass dim t b).1
  have total : g true + g false = 1 := by change e+(1-e) = 1; abel
  letI prob : ∀ b, IsProbabilityMeasure (L.law (g b) p) := fun b => L.probability _ _
  have eq : energy T e p = T.t (g true*p*g false*p*g true) := by
    change _ = T.t (e*p*(1-e)*p*e)
    rw [T.tr _ e,← mul_assoc,← mul_assoc,← mul_assoc,he.2,energy]
  rw [eq]
  exact factor_data_of_corners (μ:=fun b => L.law (g b) p) T.t.toLinearMap.toAddMonoidHom
    T.tr dim.unit g p hp.2 (fun b => (h b).2) total l
    (fun b => L.support _ _ (h b) hp (l b)) (fun b => L.rank _ _ (h b) hp (l b))
    (fun b => L.corank _ _ (h b) hp (l b)) (fun b => L.first _ _ (h b) hp (l b))
    (fun b => L.second _ _ (h b) hp (l b))

theorem one_step [Fintype I] (dim : Dimension T δ) (d : Dixmier T.t)
    (sp : Spectral A) (L : Laws T) (s : Finset I) (p : I → A) (w : I → ℝ)
    (hp : ∀ i ∈ s, Projection (p i)) (hw : ∀ i ∈ s, 0 ≤ w i) (W : ∑ i ∈ s, w i ≤ 8) :
    ∃ e, Projection e ∧ T.t e = δ ∧ (∀ b, 1/3 ≤ T.t (sides e b) ∧ T.t (sides e b) ≤ 2/3) ∧
      (∑ i ∈ s, w i * factorMesh (fun b => T.t (sides e b))
        (fun b => L.law (sides e b) (p i)) (2^256)) ≤
      (1-gamma)*(∑ i ∈ s, w i*h (T.t (p i))) + 64*rho + 8/grid := by
  let a := fun i => w i / (h (T.t (p i))+rho)
  have ha : ∀ i ∈ s, 0 ≤ a i := fun i hi =>
    div_nonneg (hw _ hi) (add_nonneg (h_nonneg _) rho_pos.le)
  obtain ⟨e,he,t,cap⟩ := common_gain dim d sp p hp ha
  refine ⟨e,he,t,sides_mass dim t,?_⟩
  let ν := fun i b => L.law (sides e b) (p i)
  letI : ∀ i b, IsProbabilityMeasure (ν i b) := fun _ _ => L.probability _ _
  have laws := fun i hi => two_corners dim L he t (hp i hi)
  apply factor_compression (ν:=ν) (x:=fun i => T.t (p i)) (y:=fun i => energy T e (p i))
    hw W laws
  intro _
  have reg := regularization (r:=fun i => T.t (p i)) hw W
    (fun i hi => factor_probability (laws i hi))
  unfold gain a at cap
  linarith only [reg,cap,rho_pos]

end EMG.TracialCut
