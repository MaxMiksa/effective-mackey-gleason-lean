import EffectiveMackeyGleason.RayFieldFit
import EffectiveMackeyGleason.SharpScalar

noncomputable section
namespace EMG.RayField
open Operator ComplexCharts SharpScalar
open scoped Matrix.L2OpNorm

theorem geometry : Geometry RealPlane.plane Triple := by
  refine ⟨?_,motion⟩
  intro k
  have pos : 0 < radius k := by unfold radius; positivity
  refine ⟨Real.sqrt (radius k),Real.sqrt_pos_of_pos pos,?_⟩
  intro a b hab
  obtain ⟨A,x,y,hx,hy,hd⟩ := RayModulus.through a b
  refine ⟨RayModulus.slice A,x,y,hx,hy,?_,RayModulus.slice_frame A⟩
  exact (Real.sqrt_lt_sqrt_iff_of_pos pos).mp (hd.trans_lt hab)

theorem cycle (x y z : Ray) (h : Triple x y z) : Triple y z x := by
  unfold Triple at *
  rw [add_comm,← add_assoc,h]

theorem normalization (p : Ray) : NineRays.trace (matrix p) = 1 :=
  NineRays.model.trace_one _ p.property.2

/-- A decomposition of the error from the quadratic moment estimate.
The excess over three frame bounds is retained explicitly. -/
theorem moment_marginals :
    letI := borel Ray
    Marginals Triple matrix (41/8) := by
  letI := borel Ray
  intro m B R hm hb hf
  obtain ⟨x,y,z,h⟩ := RayModulus.frame_exists
  have hr := (abs_nonneg _).trans (hf x y z h)
  obtain ⟨L,hL⟩ := scalar_fit (g := m) ⟨hm,B,hb⟩
    (show 0 ≤ 2*R by positivity) (by
      intro x y u v z i j
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp (hf x y z i),abs_le.mp (hf u v z j)])
  let d := fun p => (m p - L (matrix p))/65
  refine ⟨L,fun p => 8*d p,fun p => -8*d p,fun p => 41*d p,fun p => ?_⟩
  have k := abs_le.mp (hL p)
  dsimp only [d]
  refine ⟨by ring,?_,?_,?_⟩ <;> apply abs_le.mpr <;> constructor <;> linarith

variable {M : Type*} [CStarAlgebra M] {f : Proj M → ℝ} {B ε : ℝ}

theorem centered_data (j : NonUnitalStarAlgHom ℂ Plane M) (d : Datum f B ε) :
    let h := fun p => pull j f p - f (push j whole)/3
    Frames Triple h (2*ε) ∧ Pairs Triple h (2*ε) :=
  projection_frames (T := Triple) (pull_join j d) (pull_complement j d)

theorem local_relation {I : Type*} [Fintype I]
    (j : NonUnitalStarAlgHom ℂ Plane M) (hj : Function.Injective j)
    (d : Datum f B ε) (hm : LocalBorel (readout f)) (φ : sa M →L[ℝ] ℝ) :
    Relation (I := I) (image j) (fun p => pull j f p - φ (image j p)) ((65/8)*ε) := by
  obtain ⟨ψ,hψ⟩ := local_fit j hj d hm
  exact subtract φ.toLinearMap (relation_of_fit ψ.toLinearMap hψ)

theorem unrestricted_relation {I : Type*} [Fintype I]
    (j : NonUnitalStarAlgHom ℂ Plane M) (d : Datum f B ε) :
    Relation (I := I) matrix (pull j f) ((1379/4)*ε) := by
  letI := borel Ray
  letI : BorelSpace Ray := ⟨rfl⟩
  rw [show (1379/4:ℝ) = 2*(18+19*(3+41/8)) by norm_num]
  exact projection_unrestricted moment_marginals geometry cycle NineRays.trace normalization
    (pull_join j d) (pull_complement j d) d.error (B := B) (fun _ => d.bound _)

end EMG.RayField
