import EffectiveMackeyGleason.CenterCut
import EffectiveMackeyGleason.CharacterMesh

noncomputable section
namespace EMG.CenterCut
open Operator TracialCut Compression Finset
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  {A : Type*} [CStarAlgebra A] {B : X → Type*} [∀ x, CStarAlgebra (B x)]
  {I : Type*} [Fintype I] (F : Fibers A B)

/-- The cutoff is an ambient projection. Evaluation need not commute
with a discontinuous functional calculus at an eigenvalue. -/
structure Spectra (F : Fibers A B) where
  laws : ∀ x, Laws (F.state x)
  cutoff : A → A → ℝ → A
  proj : ∀ e p, Projection e → Projection p → ∀ t, Projection (cutoff e p t)
  sandwich : ∀ x e p, Projection e → Projection p → 1/3 ≤ r F e x →
    TailSandwich ((laws x).law (F.ev x e) (F.ev x p))
      (fun t => r F (cutoff e p t) x / r F e x)

def child (L : Spectra F) (x : X) (e p : A) (b : Bool) (t : ℝ) :=
  r F (L.cutoff (sides e b) p t) x / r F (sides e b) x

omit [CompactSpace X] [Nonempty X] in
theorem eval_sides (x : X) (e : A) (b : Bool) :
    F.ev x (sides e b) = sides (F.ev x e) b := by cases b <;> simp [sides]

omit [CompactSpace X] [Nonempty X] in
theorem mass {e : A} (he : balanced F e) (x : X) (b : Bool) :
    1/3 ≤ r F (sides e b) x ∧ r F (sides e b) x ≤ 2/3 := by
  rw [r,eval_sides]
  exact sides_mass (F.dim x) (he.2 x) b

theorem central_compression (L : Spectra F) (s : Finset I) (p : I → A) (w : I → ℝ)
    (hp : ∀ i ∈ s, Projection (p i)) (hw : ∀ i ∈ s, 0 ≤ w i) (W : ∑ i ∈ s, w i ≤ 8) :
    ∃ e, balanced F e ∧ (∀ x b, 1/3 ≤ r F (sides e b) x ∧ r F (sides e b) x ≤ 2/3) ∧
      ∀ x, (∑ i ∈ s, w i * characterMesh (fun b => r F (sides e b) x)
        (child F L x e (p i)) (2^256)) ≤
      (1-gamma)*(∑ i ∈ s, w i*h (r F (p i) x)) + 64*rho + 8/grid := by
  obtain ⟨e,he,cap⟩ := threshold F s p w hp hw W
  refine ⟨e,he,mass F he,fun x => ?_⟩
  let ν := fun i b => (L.laws x).law (F.ev x (sides e b)) (F.ev x (p i))
  letI : ∀ i b, MeasureTheory.IsProbabilityMeasure (ν i b) :=
    fun _ _ => (L.laws x).probability _ _
  let d := fun i => energy (F.state x) (F.ev x e) (F.ev x (p i))
  apply character_compression (ν:=ν) (x:=fun i => r F (p i) x) (y:=d) hw W
  · intro i hi
    have a := two_corners (F.dim x) (L.laws x) (image F x he.1) (he.2 x) (image F x (hp i hi))
    simpa only [r,ν,eval_sides,d] using a
  · intro i hi b
    exact L.sandwich x _ _ (sides_proj he.1 b) (hp i hi) (mass F he x b).1
  · exact fun _ => cap x

end EMG.CenterCut
