import EffectiveMackeyGleason.BorelFit
import EffectiveMackeyGleason.MatrixSpace
import EffectiveMackeyGleason.Projective
import EffectiveMackeyGleason.Charges
import EffectiveMackeyGleason.Invariant

noncomputable section
namespace EMG.BlockInputs
open Fields Constants Radial
variable {W T : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup T] [Module ℝ T] {M : Model T} {S : Spectrum W} {f : W → ℝ} {G : ℝ}

theorem geometry (D : ComplexCharts.MatrixModel M) : letI := MatrixSpace.metric D
    Nonempty (Invariant.Coordinates M RealPlane.plane) := by
  letI := MatrixSpace.metric D
  exact Projective.coordinates (ComplexCharts.coordinates D) (MatrixSpace.rays D)
    (MatrixSpace.overlap_ket D) (MatrixSpace.chord D)
    (MatrixSpace.score D) (MatrixSpace.normalized D) (MatrixSpace.overlap D)

open scoped Matrix.L2OpNorm

def BorelOn (D : ComplexCharts.MatrixModel M) (g : T → ℝ) :=
  letI := MatrixSpace.metric D
  @Measurable (MatrixSpace.Ray M) ℝ (borel _) _ (fun x => g x.val)

theorem linear_continuous (D : ComplexCharts.MatrixModel M) (l : T →ₗ[ℝ] ℝ) :
    letI := MatrixSpace.metric D
    Continuous (fun x : MatrixSpace.Ray M => l x.val) := by
  letI := MatrixSpace.metric D
  obtain ⟨r,e⟩ := LinearMap.exists_leftInverse_of_injective D.val (LinearMap.ker_eq_bot.mpr D.faithful)
  have h := (l.comp r).continuous_of_finiteDimensional.comp (MatrixSpace.inducing D).continuous
  convert h using 1
  funext x
  exact congrArg l (DFunLike.congr_fun e x.val).symm

theorem subtract (D : ComplexCharts.MatrixModel M) {g : T → ℝ}
    (h : BorelOn D g) (l : T →ₗ[ℝ] ℝ) (u : ℝ) :
    BorelOn D (fun x => g x - l x - u) := by
  letI := MatrixSpace.metric D
  letI := borel (MatrixSpace.Ray M)
  letI : BorelSpace (MatrixSpace.Ray M) := ⟨rfl⟩
  change Measurable (fun x : MatrixSpace.Ray M => g x.val) at h
  exact (h.sub (linear_continuous D l).measurable).sub measurable_const

theorem borel_averages (D : ComplexCharts.MatrixModel M) {g : T → ℝ} {b r : ℝ}
    (h : BorelOn D g) (hb : ∀ x, M.ray x → |g x| ≤ b) (hf : FrameBound M g r) :
    Nonempty (Averages M g b r) := by
  letI := MatrixSpace.metric D
  letI := MatrixSpace.compact D
  exact BorelFit.averages (Invariant.modelSpace (geometry D).some) g b r
    ⟨h,b,fun x => hb _ x.property⟩ hb hf

theorem measurable_fit (D : ComplexCharts.MatrixModel M) {g : T → ℝ} {b r : ℝ}
    (h : BorelOn D g) (hr : 0 ≤ r) (hb : ∀ x, M.ray x → |g x| ≤ b) (hf : FrameBound M g r) :
    ∃ q : T →ₗ[ℝ] ℝ, ∀ x, M.ray x → |g x - q x| ≤ G₀*r :=
  borel_estimate (borel_averages D h hb hf).some hr

def LocalBorel (S : Spectrum W) (M : Model T) (f : W → ℝ) : Prop :=
  ∃ D : ComplexCharts.MatrixModel M, ∀ L : Copy S M, BorelOn D (fun x => f (L.incl x))

def Means (S : Spectrum W) (M : Model T) (f : W → ℝ) (G : ℝ) : Prop :=
  (G = G₀ ∧ LocalBorel S M f) ∨
  (G = G₁ ∧ Nonempty (ComplexCharts.MatrixModel M))

theorem slices (data : Means S M f G) : SliceData S M f G := by
  intro ψ L u b e he h hb hf
  rcases data with ⟨rfl,D,d⟩ | ⟨rfl,⟨D⟩⟩
  · exact Or.inl ⟨rfl,borel_averages D (subtract D (d L) (ψ.toLinearMap.comp L.incl) u) hb hf⟩
  · letI := MatrixSpace.metric D
    letI := MatrixSpace.compact D
    obtain ⟨C⟩ := geometry D
    exact Invariant.rayInputs (Invariant.modelSpace C) (Invariant.charts C) he hb hf

theorem scalar (D : ComplexCharts.MatrixModel M) : ScalarFit M G₁ := by
  letI := MatrixSpace.metric D
  letI := MatrixSpace.compact D
  exact Invariant.unrestricted (geometry D).some

theorem real_fit (g : RealPlane.Ray → ℝ) {B R : ℝ}
    (hr : 0 ≤ R) (hb : ∀ x, |g x| ≤ B) (hf : Poles.Bound RealPlane.plane g R)
    (x y : RealPlane.Ray) :
    ∃ a b : ℝ, |g x-a| ≤ A₃*R ∧ |g y-b| ≤ A₃*R ∧
      |a-b| ≤ 2*(B+A₃*R)*Real.sqrt (1-RealPlane.plane.L x y) := by
  obtain ⟨a,b,d,i,j,k,l⟩ := RealSlice.pair (Invariant.integration RealPlane.plane) hr hb hf
    (RealSlice.secant RealPlane.plane x y le_rfl)
  have cap := real_bootstrap ((abs_nonneg _).trans i) hr l
  exact ⟨a,b,i.trans cap,j.trans cap,k.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩

end EMG.BlockInputs
