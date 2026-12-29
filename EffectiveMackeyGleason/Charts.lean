import EffectiveMackeyGleason.BlockInputs
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

noncomputable section
namespace EMG
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {S : Spectrum X} {A : Spectrum W} {μ : X → ℝ} {G ε B : ℝ}

/-- A third-order field in the ambient real self-adjoint space. -/
structure FieldBlock (S : Spectrum X) (μ : X → ℝ) (G : ℝ) where
  V : Submodule ℝ X
  spec : Spectrum V
  incl : ∀ p, spec.proj p → S.proj p.val
  orth : ∀ p q, spec.proj p → spec.proj q → spec.orth p q → S.orth p.val q.val
  base : Type u
  [group : NormedAddCommGroup base]
  [space : NormedSpace ℝ base]
  Y : Spectrum base
  T : Type
  [add : AddCommGroup T]
  [moduleR : Module ℝ T]
  rays : Fields.Model T
  coordinates : Fields.Coordinates spec Y
  geometry : Fields.Geometry coordinates rays
  refineBase : Fields.Refinable Y
  graphs : RegularGraph.MSS
  sums : Charges.OrthogonalSums Y
  means : BlockInputs.Means spec rays (fun p => μ p.val) G

def OnBlock (L : FieldBlock S μ G) (x : X) :=
  ∃ p, L.spec.proj p ∧ p.val = x

theorem block_data (L : FieldBlock S μ G) (d : Data S μ B ε) :
    Data L.spec (fun p => μ p.val) B ε :=
  ⟨d.bound_nonneg,d.error_nonneg,d.zero,fun p hp => d.bound _ (L.incl p hp),
    fun p q hp hq h => d.add _ _ (L.incl p hp) (L.incl q hq) (L.orth p q hp hq h)⟩

theorem block_net (L : FieldBlock S μ G) (d : Data S μ B ε) (hg : 0 ≤ G) :
    Nonempty (NetInput (OnBlock L) μ G ε) := by
  letI := L.group
  letI := L.space
  letI := L.add
  letI := L.moduleR
  obtain ⟨n⟩ := Fields.net_input_of_charge (block_data L d) L.refineBase
    (Charges.charge_of_graphs L.graphs L.refineBase L.sums)
    (Radial.residual_fit (BlockInputs.slices L.means)) hg L.geometry
  obtain ⟨φ,hφ,_⟩ := Real.exists_extension_norm_eq L.V n.best
  obtain ⟨ψ,hψ,_⟩ := Real.exists_extension_norm_eq L.V n.correction
  refine ⟨⟨φ,n.radius,?_,?_,n.size,n.mesh,ψ,?_⟩⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [hφ]
    exact n.hit p hp
  · intro k r h
    exact n.minimal (k.comp L.V.subtypeL) r (fun p hp => h _ ⟨p,hp,rfl⟩)
  · rintro _ ⟨p,hp,rfl⟩
    dsimp only
    rw [hφ,hψ]
    exact n.estimate p hp

/-- Projection charts require coordinates and scalar fits, not a prescribed
approximation radius or any linear fit on the entire two-projection algebra. -/
structure Charts (S : Spectrum X) (A : Spectrum W) (μ : X → ℝ) (G : ℝ) where
  embed : W →ₗ[ℝ] X
  projected : ∀ p, A.proj p → S.proj (embed p)
  orthogonal : ∀ p q, A.proj p → A.proj q → A.orth p q → S.orth (embed p) (embed q)
  atoms : Fin 4 → W → X
  atomValue : Fin 4 → W →L[ℝ] ℝ
  atomic : ∀ i p, A.proj p → μ (atoms i p) = atomValue i p
  first : W →L[ℝ] X
  second : W →L[ℝ] X
  left : FieldBlock S μ G
  right : FieldBlock S μ G
  leftMem : ∀ p, A.proj p → OnBlock left (first p)
  rightMem : ∀ p, A.proj p → OnBlock right (second p)
  pieces : ∀ p, A.proj p →
    let l := [atoms 0 p, atoms 1 p, atoms 2 p, atoms 3 p, first p, second p]
    Cut S l ∧ l.sum = embed p

def from_charts (w : Charts S A μ G) (d : Data S μ B ε) (hg : 0 ≤ G) :
    PairInput S A μ G ε :=
  ⟨w.embed,w.projected,w.orthogonal,w.atoms,w.atomValue,w.atomic,w.first,w.second,
    OnBlock w.left,OnBlock w.right,w.leftMem,w.rightMem,(block_net w.left d hg).some,
    (block_net w.right d hg).some,w.pieces⟩

theorem charts_fit (w : Charts S A μ G) (d : Data S μ B ε) (hg : 0 ≤ G) :
    ∃ φ, Fits A (μ ∘ w.embed) φ (Constants.D G * ε) ∧
      ‖φ‖ ≤ 2 * (B + Constants.D G * ε) := single_pair d hg (from_charts w d hg)

end EMG
