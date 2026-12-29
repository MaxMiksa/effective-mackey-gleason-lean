import EffectiveMackeyGleason.AlbertScalar

/-! Reduction to three estimates on scalar fields over the same base. -/

noncomputable section
namespace EMG.Jordan.Albert

variable {Y O : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O]
  [MulOneClass O] [StarMul O] [ContinuousMul O] [ContinuousStar O]

def booleanDomain (Y : Type*) [TopologicalSpace Y] : Set (D Y) :=
  {d | ∀ i t, d i t = 0 ∨ d i t = 1}

structure ScalarFits (μ : FieldSpace Y O → ℝ) (b c r : ℝ) : Prop where
  boolean : ∃ L, Fits (fun d => μ (d,0)) (booleanDomain Y) b L
  complex : ∀ i (g : Chart Y O), ∃ L, Fits (μ ∘ g.cornerMap i) (tests i ⊤) c L
  real : ∀ g : Frame Y O, ∃ L, Fits (μ ∘ g.push) projections r L

variable [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [StarModule ℝ O]
    (A : Composition O)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {μ : FieldSpace Y O → ℝ} {b c r : ℝ}

include A nm ns in
theorem ScalarFits.localFits (s : ScalarFits μ b c r) : LocalFits μ b c r := by
  refine ⟨?_,fun i g => g.fit A nm ns i (s.complex i g),fun g => g.fit A nm ns (s.real g)⟩
  obtain ⟨L,hL⟩ := s.boolean
  refine ⟨L.comp (ContinuousLinearMap.fst ℝ _ _),?_⟩
  rintro ⟨d,w⟩ ⟨hw,hd⟩
  change w = 0 at hw
  subst w
  exact hL d hd

variable [T2Space Y] [ProperSpace O] (h : Extreme Y) (basis : Axes O)
    {B : ℝ} (hb : 0 ≤ B) (bound : ∀ p ∈ projections, |μ p| ≤ B)
    (s : ScalarFits μ b c r)

def scalarCover : Σ F, AlbertCover μ F projections C(Y,O) b c r :=
  cover A h basis nm ns hb bound (s.localFits A nm ns)

include A nm ns h basis hb bound s in
theorem scalarFit (bp : 0 ≤ b) (cp : 0 ≤ c) (rp : 0 ≤ r) :
    ∃ L, Fits μ projections (5*r + b + 39*c) L :=
  (scalarCover A nm ns h basis hb bound s).2.fit bp cp rp

include A nm ns h basis s in
theorem matrixFit (bp : 0 ≤ b) (cp : 0 ≤ c) (rp : 0 ≤ r)
    (bounded : ∃ M, ∀ p, (∀ t, matrix p t * matrix p t = matrix p t) → |μ p| ≤ M) :
    ∃ L, Fits μ {p | ∀ t, matrix p t * matrix p t = matrix p t} (5*r + b + 39*c) L := by
  obtain ⟨M,hM⟩ := bounded
  have eq : {p : FieldSpace Y O | ∀ t, matrix p t * matrix p t = matrix p t} =
      projections := Set.ext fun p =>
    ⟨ofMatrix A ns (hermitian p),fun hp => square A ns hp⟩
  rw [eq]
  exact scalarFit A nm ns h basis (abs_nonneg M)
    (fun p hp => (hM p (square A ns hp)).trans (le_abs_self M)) s bp cp rp

end EMG.Jordan.Albert
