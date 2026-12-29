import EffectiveMackeyGleason.Pair
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.CStarAlgebra.Classes

noncomputable section
namespace EMG.Operator

variable (M : Type*) [CStarAlgebra M]

def sa : Submodule ℝ M where
  carrier := {x | IsSelfAdjoint x}
  add_mem' := fun ha hb => IsSelfAdjoint.add ha hb
  zero_mem' := IsSelfAdjoint.zero _
  smul_mem' := by
    intro r x hx
    change star x = x at hx
    change star (r • x) = r • x
    rw [star_smul, star_trivial, hx]

abbrev Plane := Matrix (Fin 3) (Fin 3) ℂ

abbrev Ray := {r : Plane // IsSelfAdjoint r ∧ r*r = r ∧ Matrix.trace r = 1}

variable {M}

def image (j : NonUnitalStarAlgHom ℂ Plane M) (r : Ray) : sa M :=
  ⟨j r.val, r.property.1.map j⟩

def LocalBorel (μ : sa M → ℝ) : Prop :=
  ∀ j : NonUnitalStarAlgHom ℂ Plane M, Function.Injective j →
    @Measurable Ray ℝ (borel Ray) _ (fun r => μ (image j r))

def Projection (p : M) := IsSelfAdjoint p ∧ p*p = p

def AbelianCorner (a : M) : Prop :=
  ∀ x y : M, (a*x*a)*(a*y*a) = (a*y*a)*(a*x*a)

def NoCentralTwo (M : Type*) [CStarAlgebra M] : Prop :=
  ∀ a b : M, Projection a → Projection b → a*b = 0 →
    (∀ x : M, (a+b)*x = x*(a+b)) → AbelianCorner a →
    (∃ v : M, star v * v = a ∧ v * star v = b) → a+b = 0

structure Model (M : Type*) [CStarAlgebra M] where
  spectral : Spectrum (sa M)
  proj : ∀ p, spectral.proj p ↔ Projection (p : M)
  orth : ∀ p q, spectral.orth p q ↔ (p : M)*(q : M) = 0

theorem image_projection (j : NonUnitalStarAlgHom ℂ Plane M) (r : Ray) :
    Projection ((image j r : sa M) : M) :=
  ⟨r.property.1.map j, (map_mul j r.val r.val).symm.trans (congrArg j r.property.2.1)⟩

theorem projection_unit {p : M} (hp : Projection p) : ‖p‖ ≤ 1 := by
  have e : ‖p‖ * ‖p‖ = ‖p‖ := by
    rw [← CStarRing.norm_star_mul_self, hp.1, hp.2]
  nlinarith


abbrev Proj (M : Type*) [CStarAlgebra M] := {p : sa M // Projection p.val}

def zeroProj (M : Type*) [CStarAlgebra M] : Proj M :=
  ⟨0,IsSelfAdjoint.zero _,zero_mul _⟩

open scoped Classical in
def readout (f : Proj M → ℝ) (x : sa M) :=
  if h : Projection x.val then f ⟨x,h⟩ else 0

theorem readout_proj (f : Proj M → ℝ) (p : Proj M) : readout f p.val = f p := by
  simp [readout,p.property]

structure Datum (f : Proj M → ℝ) (B ε : ℝ) : Prop where
  error : 0 ≤ ε
  zero : f (zeroProj M) = 0
  bound : ∀ p, |f p| ≤ B
  binary : ∀ p q r : Proj M, p.val.val * q.val.val = 0 →
    r.val = p.val + q.val → |f r - f p - f q| ≤ ε

theorem datum {f : Proj M → ℝ} {B ε : ℝ} (w : Model M) (d : Datum f B ε) :
    Data w.spectral (readout f) B ε := by
  refine ⟨(abs_nonneg _).trans (d.bound (zeroProj M)), d.error,
    (readout_proj f (zeroProj M)).trans d.zero, ?_, ?_⟩
  · intro p hp
    have k := (w.proj p).mp hp
    simpa [readout,k] using d.bound ⟨p,k⟩
  · intro p q hp hq ho
    have a := (w.proj p).mp hp
    have b := (w.proj q).mp hq
    have r := (w.proj _).mp (w.spectral.sum_proj hp hq ho)
    simpa only [defect,readout,dif_pos a,dif_pos b,dif_pos r] using
      d.binary ⟨p,a⟩ ⟨q,b⟩ ⟨p+q,r⟩ ((w.orth p q).mp ho) rfl

end EMG.Operator
