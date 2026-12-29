import EffectiveMackeyGleason.RayFieldRotation
import EffectiveMackeyGleason.RayModulus

noncomputable section
namespace EMG.RayField

open ComplexCharts Operator
open scoped Matrix.L2OpNorm InnerProductSpace ComplexConjugate

theorem action_one (x : Space) : Matrix.toEuclideanLin (1:Mat) x = x := by
  rw [Matrix.toEuclideanLin_apply,Matrix.one_mulVec]
  rfl

/-- A skew unitary exchanging two orthogonal directions, up to sign. -/
theorem quarter_turn {x w : Space} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪x,w⟫_ℂ = 0) :
    ∃ K : Mat, star K = -K ∧ K*K = -1 ∧ Matrix.toEuclideanLin K x = w := by
  let v := x - Complex.I • w
  have hv : ⟪v,v⟫_ℂ = 2 := by
    simp only [v,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      unit_inner hx,unit_inner hw,ho,inner_eq_zero_symm.mp ho,Complex.conj_I,
      mul_zero,mul_one,neg_mul,Complex.I_mul_I]
    linear_combination -Complex.I_mul_I
  have hvx : ⟪v,x⟫_ℂ = 1 := by
    simp [v,inner_sub_left,inner_smul_left,unit_inner hx,inner_eq_zero_symm.mp ho]
  have sq : outer v * outer v = outer v + outer v := by
    apply Matrix.toEuclideanLin.injective
    ext u : 1
    rw [action_mul,map_add,LinearMap.add_apply,outer_action,outer_action,
      inner_smul_right,hv,mul_two,add_smul]
  let A := outer v - 1
  have hs : star A = A := by
    rw [show A = outer v - 1 from rfl,star_sub,star_one,
      show star (outer v) = outer v from outer_self v]
  have ha : A*A = 1 := by
    unfold A
    rw [sub_mul,mul_sub,one_mul,mul_one,sq]
    abel
  obtain ⟨h,k⟩ := imaginary_symmetry hs ha
  refine ⟨_,h,k,?_⟩
  unfold A
  rw [map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,action_one,
    outer_action,hvx,one_smul]
  rw [show v-x = -(Complex.I • w) by unfold v; abel,smul_neg,smul_smul,
    Complex.I_mul_I,neg_one_smul,neg_neg]

def transport (U : Mat) (hu : U ∈ unitary Mat) (p : Ray) : Ray :=
  ⟨U*p.val*star U,conjugate_ray hu p.property⟩

def Triple (p q r : Ray) := p.val + q.val + r.val = 1

theorem transport_frame (U : Mat) (hu : U ∈ unitary Mat)
    (p q r : Ray) (h : Triple p q r) :
    Triple (transport U hu p) (transport U hu q) (transport U hu r) := by
  unfold Triple transport
  dsimp only
  rw [← add_mul,← add_mul,← mul_add,← mul_add,show p.val+q.val+r.val = 1 from h,mul_one]
  exact hu.2

theorem transport_hit {U : Mat} (hu : U ∈ unitary Mat) {p q : Ray} {x y : Space}
    (hp : Matrix.toEuclideanLin p.val x = x) (hq : q.val = outer y)
    (hit : Matrix.toEuclideanLin U x = y) : transport U hu p = q := by
  have f : (transport U hu p).val*q.val = q.val := by
    rw [hq]
    apply outer_fixed
    change Matrix.toEuclideanLin (U*p.val*star U) y = y
    rw [← hit,← action_mul,mul_assoc (U*p.val),show star U*U = 1 from hu.1,
      mul_one,action_mul,hp]
  have t := (transport U hu p).property
  obtain ⟨he,ht⟩ := fixed_ray_unique t q.property f
  exact Subtype.ext (sub_eq_zero.mp (trace_faithful (t.1.sub q.property.1) he ht))

theorem residual_distance {p q : Ray} {x y : Space} (hy : ‖y‖ = 1)
    (hp : p.val = outer x) (hq : q.val = outer y) :
    ‖y - ⟪x,y⟫_ℂ • x‖ ≤ dist p q := by
  let op := fun z : Space => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (outer z))
  have act (z v : Space) : op z v = ⟪z,v⟫_ℂ • z := outer_action z v
  have est := (op y - op x).le_opNorm y
  rw [ContinuousLinearMap.sub_apply,act,act,unit_inner hy,one_smul,hy,mul_one] at est
  change _ ≤ dist p.val q.val
  rw [hp,hq]
  change _ ≤ dist (op x) (op y)
  rw [dist_comm,dist_eq_norm]
  exact est

theorem motion (p q : Ray) :
    ∃ V : Ray → Ray, V p = q ∧ (∀ r, dist r (V r) ≤ dist p q) ∧
      ∀ x y z, Triple x y z → Triple (V x) (V y) (V z) := by
  obtain ⟨x,hx,hp⟩ := operator_vector p
  obtain ⟨z,hz,hq⟩ := operator_vector q
  obtain ⟨t,ht,et⟩ := adjust ⟪x,z⟫_ℂ
  let y := t • z
  let a := ‖⟪x,z⟫_ℂ‖
  have hy : ‖y‖ = 1 := by rw [show y = t • z from rfl,norm_smul,ht,hz,one_mul]
  have ey : q.val = outer y := hq.trans (RayModulus.outer_phase z t ht).symm
  have e : ⟪x,y⟫_ℂ = (a:ℂ) := by unfold y; rw [inner_smul_right,et]
  obtain ⟨b,w,hw,ho,hb⟩ := second x y hx a e
  have hab : a^2+b^2 = 1 := by
    have u := unit_inner hy
    rw [← hb] at u
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,unit_inner hx,unit_inner hw,ho,inner_eq_zero_symm.mp ho,
      mul_zero,mul_one,zero_add,add_zero] at u
    rw [sq,sq]
    exact_mod_cast u
  have d := residual_distance hy hp ey
  rw [e,show y - (a:ℂ) • x = (b:ℂ) • w by rw [← hb]; abel,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,hw,mul_one] at d
  obtain ⟨K,hs,hk,act⟩ := quarter_turn hx hw ho
  have ku : K ∈ unitary Mat := ⟨by rw [hs,neg_mul,hk,neg_neg],by rw [hs,mul_neg,hk,neg_neg]⟩
  have u := turn_unitary hs hk hab
  refine ⟨transport _ u,transport_hit (x := x) u ?_ ey ?_,?_,transport_frame _ u⟩
  · rw [hp,outer_action,unit_inner hx,one_smul]
  · rw [turn,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,action_one,act,hb]
  · intro r
    change dist r.val (transport _ u r).val ≤ _
    rw [dist_comm,dist_eq_norm]
    exact (displacement r.property.1 r.property.2.1 ku u).trans d

end EMG.RayField
