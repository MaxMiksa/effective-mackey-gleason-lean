import EffectiveMackeyGleason.RayFieldFit

noncomputable section
namespace EMG.RayField
open Operator ComplexCharts
open scoped Matrix.L2OpNorm

theorem trace_positive (p : Face) : 0 ≤ p.val.trace.re := by
  have e := trace_norm p.val
  rw [show p.val.conjTranspose = p.val from p.property.1,p.property.2] at e
  rw [e]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_upper (p : Face) : p.val.trace.re ≤ 3 := by
  let q : Face := ⟨1-p.val,(IsSelfAdjoint.one _).sub p.property.1,by
    rw [sub_mul,one_mul,mul_sub,mul_one,p.property.2,sub_self,sub_zero]⟩
  have h := trace_positive q
  change 0 ≤ (1-p.val).trace.re at h
  rw [Matrix.trace_sub,Matrix.trace_one,Complex.sub_re] at h
  norm_num at h
  linarith

theorem peel (p : Face) (hp : p.val ≠ 0) :
    ∃ (r : Ray) (q : Face), p.val = r.val + q.val ∧ r.val*q.val = 0 ∧
      q.val.trace.re = p.val.trace.re - 1 := by
  have hn : ∃ v, Matrix.toEuclideanLin p.val v ≠ 0 := by
    by_contra! h
    exact hp (Matrix.toEuclideanLin.injective (by rw [map_zero]; exact LinearMap.ext h))
  obtain ⟨v,hv⟩ := hn
  obtain ⟨x,hx,h⟩ : ∃ x : Space, ‖x‖ = 1 ∧ Matrix.toEuclideanLin p.val x = x := by
    refine ⟨_,normalize _ hv,?_⟩
    rw [map_smul,← action_mul,p.property.2]
  let r := RayModulus.ray x hx
  have a : p.val*r.val = r.val := outer_fixed h
  have b := congrArg star a
  rw [star_mul,r.property.1,p.property.1] at b
  let q : Face := ⟨p.val-r.val,p.property.1.sub r.property.1,by
    rw [sub_mul,mul_sub,mul_sub,p.property.2,a,b,r.property.2.1,sub_self,sub_zero]⟩
  refine ⟨r,q,?_,?_,?_⟩
  · change p.val = r.val + (p.val-r.val)
    abel
  · change r.val*(p.val-r.val) = 0
    rw [mul_sub,b,r.property.2.1,sub_self]
  · change (p.val-r.val).trace.re = _
    rw [Matrix.trace_sub,r.property.2.2,Complex.sub_re,Complex.one_re]

theorem trace_lower (p : Face) (hp : p.val ≠ 0) : 1 ≤ p.val.trace.re := by
  obtain ⟨_,q,_,_,h⟩ := peel p hp
  linarith [trace_positive q]

variable {M : Type*} [CStarAlgebra M] {f : Proj M → ℝ} {B ε : ℝ}

theorem extend_lines (j : NonUnitalStarAlgHom ℂ Plane M) (d : Datum f B ε)
    (φ : sa M →L[ℝ] ℝ) (line : ∀ p : Ray, |pull j f p - φ (image j p)| ≤ (65/8)*ε)
    (n : ℕ) (p : Face) (h : p.val.trace.re ≤ n) (hp : p.val ≠ 0) :
    |f (push j p) - φ (push j p).val| ≤ ((73/8)*n - 1)*ε := by
  induction n generalizing p with
  | zero =>
    norm_num at h
    linarith [trace_lower p hp]
  | succ n ih =>
    obtain ⟨r,q,e,o,t⟩ := peel p hp
    have a : |f (push j (pole r)) - φ (push j (pole r)).val| ≤ (65/8)*ε := line r
    by_cases hz : q.val = 0
    · rw [hz,add_zero] at e
      rw [show p = pole r from Subtype.ext e]
      push_cast
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) d.error]
    have k : (push j p).val = (push j (pole r)).val + (push j q).val := by
      apply Subtype.ext
      change j p.val = j r.val + j q.val
      rw [e,map_add]
    have b := d.binary (push j (pole r)) (push j q) (push j p)
      (by change j r.val*j q.val = 0; rw [← map_mul,o,map_zero]) k
    push_cast at h ⊢
    have c := ih q (by linarith) hz
    have s := congrArg φ k
    rw [map_add] at s
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp a,abs_le.mp b,abs_le.mp c]

/-- A single continuous functional controls all projections in a scalar copy,
including the zero and support projections. -/
theorem corner_fit (j : NonUnitalStarAlgHom ℂ Plane M) (hj : Function.Injective j)
    (d : Datum f B ε) (hm : LocalBorel (readout f)) :
    ∃ φ : sa M →L[ℝ] ℝ, (∀ p : Ray, |pull j f p - φ (image j p)| ≤ (65/8)*ε) ∧
      ∀ p : Face, |f (push j p) - φ (push j p).val| ≤ (211/8)*ε := by
  obtain ⟨φ,line⟩ := local_fit j hj d hm
  refine ⟨φ,line,fun p => ?_⟩
  by_cases h : p.val = 0
  · have z : push j p = zeroProj M := by
      apply Subtype.ext
      apply Subtype.ext
      change j p.val = 0
      rw [h,map_zero]
    rw [z,d.zero,show (zeroProj M).val = 0 from rfl,map_zero,sub_zero,abs_zero]
    exact mul_nonneg (by norm_num) d.error
  have a := extend_lines j d φ line 3 p (by simpa using trace_upper p) h
  norm_num at a
  linarith

end EMG.RayField
