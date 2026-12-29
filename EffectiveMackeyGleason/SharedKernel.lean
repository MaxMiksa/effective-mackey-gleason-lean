import EffectiveMackeyGleason.SharedEnvelope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Coupled frame integrals and the two latitude kernels. -/
noncomputable section
namespace EMG.SharedLine
open MeasureTheory

variable {Y Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  [AddCommGroup E] [Module ℝ E] {T : Y → Y → Y → Prop}
  {A : Y → E} {f : Y → ℝ} {R : ℝ}

/-- The third line is common. Only the four other marginals are integrated. -/
structure Coupling (T : Y → Y → Y → Prop) (Ω : Type*) [MeasurableSpace Ω] where
  x : Ω → Y
  y : Ω → Y
  z : Ω → Y
  w : Ω → Y
  mx : Measurable x
  my : Measurable y
  mz : Measurable z
  mw : Measurable w
  shared : ∀ u, ∃ n, T (x u) (y u) n ∧ T (z u) (w u) n

def Coupling.test (F : Coupling T Ω) (f : Y → ℝ) (u : Ω) :=
  f (F.x u) + f (F.y u) - (f (F.z u) + f (F.w u))

def Coupling.mean (F : Coupling T Ω) (μ : Measure Ω) (f : Y → ℝ) :=
  ∫ u, F.test f u ∂μ

theorem Coupling.estimate (F : Coupling T Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : Measurable f) (hd : difference T f R) : |F.mean μ f| ≤ R := by
  have meas : Measurable (F.test f) :=
    ((hm.comp F.mx).add (hm.comp F.my)).sub ((hm.comp F.mz).add (hm.comp F.mw))
  have cmp : ∀ u, |F.test f u| ≤ R := by
    intro u
    obtain ⟨n,i,j⟩ := F.shared u
    exact hd _ _ _ _ _ i j
  have int : Integrable (F.test f) μ :=
    Integrable.mono' (integrable_const R) meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact cmp u)
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono int.abs (integrable_const R) cmp).trans
  simp [Measure.real]

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}

/-- The marginal identities do not depend on a frame error hypothesis. -/
def Representation (T : Y → Y → Y → Prop) (A : Y → E)
    (μ : Measure Ω) (ν : Measure Ω') : Prop :=
  ∀ (f : Y → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
    ∃ L : E →ₗ[ℝ] ℝ, ∀ y, ∃ (F : Coupling T Ω) (G : Coupling T Ω'),
      f y - L (A y) = F.mean μ f + G.mean ν f

theorem Representation.fit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (law : Representation T A μ ν) {B : ℝ}
    (hm : Measurable f) (hb : ∀ y, |f y| ≤ B) (hd : difference T f R) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ y, |f y - L (A y)| ≤ 2*R := by
  obtain ⟨L,hL⟩ := law f B hm hb
  refine ⟨L,fun y => ?_⟩
  obtain ⟨F,G,h⟩ := hL y
  rw [h,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (F.estimate μ hm hd) (G.estimate ν hm hd))

/-- Complex latitude: the zero-latitude term cancels between the two couplings.
The two forms give the uniform and first latitude moments, respectively. -/
theorem complex_representation
    (law : ∀ (f : Y → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
      ∃ C Q : E →ₗ[ℝ] ℝ, ∀ y, ∃ (F : Coupling T Ω) (G : Coupling T Ω') (z : ℝ),
        F.mean μ f = f y + z - 6*Q (A y) ∧ G.mean ν f = 3*C (A y) - z - 6*Q (A y)) :
    Representation T A μ ν := by
  intro f B hm hb
  obtain ⟨C,Q,h⟩ := law f B hm hb
  refine ⟨(12:ℝ) • Q - (3:ℝ) • C,fun y => ?_⟩
  obtain ⟨F,G,z,i,j⟩ := h y
  refine ⟨F,G,?_⟩
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,i,j]
  ring

/-- Real latitude in the height variable u = sqrt(t). -/
def weight (u : ℝ) := (3*u^2+1)/2
def tail (u : ℝ) := 3*u*(1-u)+1-u

theorem height_density (u : ℝ) :
    4*u + weight u - 2*tail u = (15*u^2-3)/2 := by
  unfold weight tail
  ring

theorem real_representation
    (law : ∀ (f : Y → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
      ∃ C Q : E →ₗ[ℝ] ℝ, ∀ y, ∃ (F : Coupling T Ω) (G : Coupling T Ω'),
        ∃ H : (ℝ → ℝ) →ₗ[ℝ] ℝ, H (fun _ => 1) = C (A y) ∧ H (fun u => u^2) = Q (A y) ∧
          F.mean μ f = f y - H (fun u => 4*u) ∧ G.mean ν f = 2*H tail - H weight) :
    Representation T A μ ν := by
  intro f B hm hb
  obtain ⟨C,Q,h⟩ := law f B hm hb
  refine ⟨(15/2:ℝ) • Q - (3/2:ℝ) • C,fun y => ?_⟩
  obtain ⟨F,G,H,c,q,i,j⟩ := h y
  refine ⟨F,G,?_⟩
  have eq : (fun u : ℝ => 4*u) + weight - (2:ℝ) • tail =
      (15/2:ℝ) • (fun u : ℝ => u^2) - (3/2:ℝ) • (fun _ : ℝ => (1:ℝ)) := by
    funext u
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith [height_density u]
  have k := congrArg H eq
  simp only [map_sub,map_add,map_smul,smul_eq_mul,c,q] at k
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,i,j]
  linarith

end EMG.SharedLine
