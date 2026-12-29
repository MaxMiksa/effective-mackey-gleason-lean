import EffectiveMackeyGleason.AlbertPhases
import EffectiveMackeyGleason.AlbertComplex

/-! Continuous coordinate recovery and transfer of fits from scalar fields. -/

noncomputable section
namespace EMG.Jordan.Albert
open scoped RealInnerProductSpace

variable {Y O : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O]

def dot (v : C(Y,O)) : C(Y,O) →L[ℝ] C(Y,ℝ) :=
  LinearMap.mkContinuous
    ({ toFun := fun x : C(Y,O) => (⟨fun t => ⟪v t,x t⟫,v.continuous.inner x.continuous⟩ : C(Y,ℝ))
       map_add' := by intros; ext; simp [inner_add_right]
       map_smul' := by intros; ext; simp [real_inner_smul_right] } :
       C(Y,O) →ₗ[ℝ] C(Y,ℝ)) ‖v‖ (by
        intro x
        apply (ContinuousMap.norm_le _ (by positivity)).mpr
        intro t
        change ‖⟪v t,x t⟫‖ ≤ _
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (v.norm_coe_le_norm t) (x.norm_coe_le_norm t)
            (norm_nonneg _) (norm_nonneg _)))

variable [MulOneClass O] [StarMul O] [ContinuousMul O] [ContinuousStar O]

namespace Frame

def read (g : Frame Y O) : FieldSpace Y O →L[ℝ] FieldSpace Y ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
    (dot ⟨g.axis i,g.axis_continuous i⟩).comp (entry i))

omit [CompactSpace Y] [ContinuousMul O] [ContinuousStar O] in
theorem norm_direction (g : Frame Y O) (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖)
    (ns : ∀ x : O, ‖star x‖ = ‖x‖) (i : Fin 3) (t : Y) :
    ⟪g.axis i t,g.axis i t⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,g.norm_axis nm ns,one_pow]

theorem push_read (g : Frame Y O) (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖)
    (ns : ∀ x : O, ‖star x‖ = ‖x‖) {p : FieldSpace Y O} (hp : p ∈ g.model) :
    g.push (g.read p) = p := by
  refine Prod.ext rfl ?_
  funext i
  ext t
  change ⟪g.axis i t,p.2 i t⟫ • g.axis i t = p.2 i t
  obtain ⟨a,ha⟩ := hp.2 i t
  rw [ha,real_inner_smul_right,g.norm_direction nm ns,mul_one]

theorem read_push (g : Frame Y O) (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖)
    (ns : ∀ x : O, ‖star x‖ = ‖x‖) (p : FieldSpace Y ℝ) :
    g.read (g.push p) = p := by
  refine Prod.ext rfl ?_
  funext i
  ext t
  change ⟪g.axis i t,p.2 i t • g.axis i t⟫ = p.2 i t
  rw [real_inner_smul_right,g.norm_direction nm ns,mul_one]

variable [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

theorem model_image (g : Frame Y O) (A : Composition O)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖) :
    g.model = g.push '' projections := by
  ext p
  constructor
  · intro hp
    have e := g.push_read nm ns hp
    exact ⟨g.read p,(g.push_iff A nm ns _).mp (e.symm ▸ hp.1),e⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(g.push_iff A nm ns x).mpr hx,fun i t => ⟨x.2 i t,rfl⟩⟩

theorem fit (g : Frame Y O) (A : Composition O)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {μ : FieldSpace Y O → ℝ} {r : ℝ}
    (fit : ∃ L, Fits (μ ∘ g.push) projections r L) : ∃ L, Fits μ g.model r L := by
  obtain ⟨L,hL⟩ := fit
  rw [g.model_image A nm ns]
  refine ⟨L.comp g.read,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [ContinuousLinearMap.comp_apply,g.read_push nm ns]
  exact hL x hx

end Frame

namespace Chart

omit [CompactSpace Y] [ContinuousMul O] [ContinuousStar O] in
theorem orthogonal (g : Chart Y O) (A : Composition O)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖) (t : Y) :
    ⟪g.u t,g.u t * g.j t⟫ = 0 := by
  have add (x y : O) : star (x+y) = star x + star y := by
    rw [A.conjugate,A.conjugate x,A.conjugate y,map_add,mul_add,add_smul]
    abel
  have e : ‖g.u t + g.u t * g.j t‖ = ‖g.u t - g.u t * g.j t‖ := by
    have h := ns (1+g.j t)
    rw [add,star_one,(g.imag t).2.1,← sub_eq_add_neg] at h
    have k := congrArg (fun a => ‖g.u t‖ * a) h
    simpa only [← nm,A.rightSub,rightAdd A,mul_one] using k.symm
  have eq := congrArg (fun r : ℝ => r^2) e
  simp only [norm_add_sq_real,norm_sub_sq_real] at eq
  linarith

def second (g : Chart Y O) : C(Y,O) :=
  ⟨fun t => g.u t * g.j t,g.u.continuous.mul g.j.continuous⟩

def encode (g : Chart Y O) (x : C(Y,ℂ)) : C(Y,O) :=
  ⟨fun t => (x t).re • g.u t + (x t).im • g.second t,
    ((Complex.continuous_re.comp x.continuous).smul g.u.continuous).add ((Complex.continuous_im.comp x.continuous).smul g.second.continuous)⟩

def decode (g : Chart Y O) : C(Y,O) →L[ℝ] C(Y,ℂ) :=
  let ofReal := Complex.ofRealCLM.compLeftContinuousCompact Y
  ofReal.comp (dot g.u) + Complex.I • (ofReal.comp (dot g.second))

omit [ContinuousStar O] in
theorem decode_apply (g : Chart Y O) (x : C(Y,O)) (t : Y) :
    g.decode x t = ⟨⟪g.u t,x t⟫,⟪g.second t,x t⟫⟩ := by
  change (⟪g.u t,x t⟫ : ℂ) + Complex.I * (⟪g.second t,x t⟫ : ℂ) = _
  apply Complex.ext <;> simp

end Chart
end EMG.Jordan.Albert
