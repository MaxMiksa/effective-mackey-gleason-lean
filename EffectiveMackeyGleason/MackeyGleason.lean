import EffectiveMackeyGleason.Operator
import EffectiveMackeyGleason.Charts
import EffectiveMackeyGleason.Main
import EffectiveMackeyGleason.Corners
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import EffectiveMackeyGleason.Flow

noncomputable section
namespace EMG.Operator
open Constants Corners

universe v
variable {M : Type v} [CStarAlgebra M]

/-- The ambient projection calculus is tied to the algebra, not just to an
unrelated ordered type. -/
structure Realization (M : Type v) [CStarAlgebra M] (P : Type v)
    [CompleteLattice P] [HasCompl P] [Geometry P] where
  val : P → M
  proj : ∀ p, Projection (val p)
  onto : ∀ x, Projection x → ∃ p, val p = x
  injective : Function.Injective val
  faithful : ∀ p, val p = 0 → p = ⊥
  orth : ∀ a b, a ≤ bᶜ → val a * val b = 0
  join : ∀ a b, a ≤ bᶜ → val (a ⊔ b) = val a + val b
  center : ∀ p, Geometry.central p → ∀ x, val p*x = x*val p
  abelian : ∀ p, Abelian p → AbelianCorner (val p)
  equiv : ∀ a b, Geometry.eqv a b → ∃ w, star w * w = val a ∧ w * star w = val b

variable {P : Type v} [CompleteLattice P] [HasCompl P] [Geometry P]

theorem no_two (r : Realization M P) (h : NoCentralTwo M) : NoI2 P := by
  rintro _ hu a b hab he ha rfl
  apply r.faithful
  rw [r.join a b hab]
  exact h _ _ (r.proj a) (r.proj b) (r.orth a b hab)
    (by simpa only [r.join a b hab] using r.center _ hu) (r.abelian a ha) (r.equiv _ _ he)

/-- A faithful representation whose range is its bicommutant. -/
structure Representation (M : Type v) [CStarAlgebra M] where
  H : Type v
  [group : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  action : M →⋆ₐ[ℂ] (H →L[ℂ] H)
  faithful : Function.Injective action
  closed : ∀ T : H →L[ℂ] H,
    (∀ U : H →L[ℂ] H, (∀ x, Commute U (action x)) → Commute U T) →
    ∃ x, action x = T

attribute [local instance] Representation.group Representation.inner Representation.complete

def Generated (r : Representation M) (x y z : sa M) : Prop :=
  ∀ U : r.H →L[ℂ] r.H, Commute U (r.action x.val) → Commute U (r.action y.val) →
    Commute U (r.action z.val)

/-- The two-projection representation and the net estimates for its
third-copy embeddings are required separately for each pair. -/
structure Diagram (S : Spectrum (sa M)) (r : Realization M P) (ρ : Representation M)
    (μ : sa M → ℝ) (G : ℝ) (x y : sa M) where
  W : Submodule ℝ (sa M)
  A : Spectrum W
  generated : ∀ z, z ∈ W ↔ Generated ρ x y z
  inherited : ∀ p, A.proj p ↔ S.proj p.val
  px : ∃ p, A.proj p ∧ p.val = x
  py : ∃ p, A.proj p ∧ p.val = y
  corner : Type v
  [lattice : CompleteLattice corner]
  [complement : HasCompl corner]
  [geometry : Geometry corner]
  diagonal : Diagonal corner
  stable : Stable corner
  dense : SigmaDense corner
  copies : Copies corner P
  first_faithful : Function.Injective copies.first
  second_faithful : Function.Injective copies.second
  common : ∀ z : M, (r.val (copies.first ⊤) + r.val (copies.second ⊤))*z = 0 ↔
    ∃ a b c d : M, z = a+b+c+d ∧ x.val*a = 0 ∧ y.val*a = 0 ∧
      x.val*b = 0 ∧ y.val*b = b ∧ x.val*c = c ∧ y.val*c = 0 ∧
      x.val*d = d ∧ y.val*d = d
  charts : ∀ f g, diagonal.mem f → diagonal.mem g → f ≤ gᶜ → f ⊔ g = ⊤ →
    Third copies f → Third copies g →
    ∃ w : Charts S A μ G, (∀ p, w.embed p = p.val) ∧
      (∀ p, (w.first p).val = p.val.val * (r.val (copies.first f)+r.val (copies.second f))) ∧
      (∀ p, (w.second p).val = p.val.val * (r.val (copies.first g)+r.val (copies.second g)))

def PairFits (S : Spectrum (sa M)) (μ : sa M → ℝ) (B ε G : ℝ) : Prop :=
  ∀ x y, S.proj x → S.proj y → ∃ (W : Submodule ℝ (sa M)) (A : Spectrum W),
    (∃ ρ : Representation M, ∀ z, z ∈ W ↔ Generated ρ x y z) ∧
    (∀ p, A.proj p ↔ S.proj p.val) ∧
    (∃ p, A.proj p ∧ p.val = x) ∧ (∃ p, A.proj p ∧ p.val = y) ∧
    ∃ φ, Fits A (fun p => μ p.val) φ (D G * ε) ∧ ‖φ‖ ≤ 2*(B + D G * ε) ∧
      ∀ z : W, |lift S μ z.val - φ z| ≤ 2*(D G * ε)*‖z.val‖

variable {S : Spectrum (sa M)} {μ : sa M → ℝ} {B ε G : ℝ}

theorem pair_fits (r : Realization M P) (ρ : Representation M) (no : NoCentralTwo M) (d : Data S μ B ε)
    (loc : ∀ x y z, Generated ρ x y z → ∀ n, Generated ρ x y (S.digit z n))
    (hg : 0 ≤ G) (atlas : ∀ x y, S.proj x → S.proj y → Nonempty (Diagram S r ρ μ G x y)) :
    PairFits S μ B ε G := by
  intro x y hx hy
  obtain ⟨w⟩ := atlas x y hx hy
  letI := w.lattice
  letI := w.complement
  letI := w.geometry
  obtain ⟨f,g,hf,hg',o,t,a,b⟩ :=
    twoThirdCopies w.diagonal w.stable w.dense w.copies (no_two r no)
  obtain ⟨j,ej,_,_⟩ := w.charts f g hf hg' o t a b
  obtain ⟨φ,hφ,n⟩ := charts_fit j d hg
  refine ⟨w.W,w.A,⟨ρ,w.generated⟩,w.inherited,w.px,w.py,φ,?_,n,?_⟩
  · intro p hp
    simpa only [Function.comp_apply,ej] using hφ p hp
  intro z
  obtain ⟨ψ,ext,_⟩ := Real.exists_extension_norm_eq w.W φ
  have near (a : sa M) (ha : a ∈ w.W) (i : ℕ) :
      |μ (S.digit a i) - ψ (S.digit a i)| ≤ D G * ε := by
    have mem := (w.generated _).mpr (loc x y a ((w.generated _).mp ha) i)
    let p : w.W := ⟨S.digit a i,mem⟩
    have pp := (w.inherited p).mpr (S.is_digit a i)
    have q := hφ p pp
    rw [Function.comp_apply,ej,← ext] at q
    exact q
  rw [← ext]
  exact spectral_transfer d ψ (mul_nonneg (D_pos hg).le d.error_nonneg) z.val
    (near _ z.property) (near _ (w.W.neg_mem z.property))

/-- Remaining operator inputs. In particular the construction of the tree
and replication data is not a consequence of the numerical estimates alone. -/
structure Reduction (w : Model M) (P : Type v) [CompleteLattice P] [HasCompl P]
    [Geometry P] (μ : sa M → ℝ) (B ε G : ℝ) where
  realization : Realization M P
  repr : Representation M
  locality : ∀ x y z, Generated repr x y z → ∀ n, Generated repr x y (w.spectral.digit z n)
  atlas : ∀ x y, w.spectral.proj x → w.spectral.proj y →
    Nonempty (Diagram w.spectral realization repr μ G x y)
  compress : PairFits w.spectral μ B ε G →
    Nonempty (MixedInput (lift w.spectral μ) (c G * ε))

def Estimate (f : Proj M → ℝ) (B ε C : ℝ) :=
  ∃ φ : sa M →L[ℝ] ℝ, (∀ p, |f p - φ p.val| ≤ C*ε) ∧ ‖φ‖ ≤ 2*(B+C*ε)

variable {f : Proj M → ℝ} {w : Model M}

theorem estimate_of_conclusion {C : ℝ}
    (h : Conclusion w.spectral (readout f) B ε C) : Estimate f B ε C := by
  obtain ⟨φ,e,n⟩ := h
  refine ⟨φ,fun p => ?_,n⟩
  rw [← readout_proj f p]
  exact e p.val ((w.proj _).mpr p.property)

theorem unrestricted_of_reduction (no : NoCentralTwo M) (d : Datum f B ε)
    (input : Reduction w P (readout f) B ε G₁) (rt : Flow.Family (sa M) capacity) :
    Estimate f B ε (effective G₁) := by
  have h := datum w d
  have fit := pair_fits input.realization input.repr no h input.locality G₁_pos.le input.atlas
  exact estimate_of_conclusion (w:=w) (global_bound h G₁_pos.le (input.compress fit).some (Flow.routing rt))

theorem local_borel_of_reduction (no : NoCentralTwo M) (d : Datum f B ε) (reg : LocalBorel (readout f))
    (input : LocalBorel (readout f) → Reduction w P (readout f) B ε G₀)
    (rt : Flow.Family (sa M) capacity) : Estimate f B ε (effective G₀) := by
  have h := datum w d
  have fit := pair_fits (input reg).realization (input reg).repr no h (input reg).locality G₀_pos.le (input reg).atlas
  exact estimate_of_conclusion (w:=w) (global_bound h G₀_pos.le ((input reg).compress fit).some (Flow.routing rt))

theorem proper_estimate (d : Datum f B ε) (hg : 0 ≤ G)
    (input : ProperInput (lift w.spectral (readout f)) (c G * ε))
    (rt : Flow.Family (sa M) capacity) : Estimate f B ε (infiniteEffective G) :=
  estimate_of_conclusion (w:=w) (infinite_bound_dual (datum w d) hg input (Flow.routing rt))

end EMG.Operator
