import EffectiveMackeyGleason.AlbertScalar

/-! Products for a moving complex matrix model. The three off-diagonal
maps are different; only binary products and alternativity are used. -/

noncomputable section
namespace EMG.Jordan.Albert

variable {O : Type*} [NormedAddCommGroup O] [InnerProductSpace ℝ O] [MulOneClass O]
  [StarMul O] [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

def twist (u j : O) : ℂ →ₗ[ℝ] O where
  toFun z := z.re • u + z.im • (u*j)
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [Complex.real_smul,smul_add,smul_smul]

variable (A : Composition O)

include A in
omit [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem leftAdd (u x y : O) : (x+y)*u = x*u + y*u := by
  have h := A.leftSub (x+y) y u
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

include A in
omit [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem conjugateAdd (x y : O) : star (x+y) = star x + star y := by
  rw [A.conjugate,A.conjugate x,A.conjugate y,map_add,mul_add,add_smul]
  abel

variable {u j : O}

include A in
omit [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem twist_star (hj : star j = -j) (z : ℂ) :
    star (twist 1 j z) = twist 1 j (star z) := by
  simp [twist,conjugateAdd A,star_smul,hj,Complex.star_def]

include A in
omit [StarModule ℝ O] in
theorem action (u : O) (hj : j*j = -1) (x y : ℂ) :
    twist u j x * twist 1 j y = twist u j (x*y) := by
  have e : (u*j)*j = -u := by
    have q := congrArg star (A.alternative (star j) (star u))
    simp only [star_mul,star_star,hj] at q
    have h : u * (-1) = -u := by
      simpa [(zeroProducts A u).1] using A.rightSub u 0 1
    exact q.trans h
  simp only [twist,LinearMap.coe_mk,AddHom.coe_mk,Complex.mul_re,Complex.mul_im,one_mul,
    leftAdd A,rightAdd A,smul_mul_assoc,mul_smul_comm,mul_one,e]
  module

variable (nm : ∀ a b : O, ‖a*b‖ = ‖a‖*‖b‖) (ns : ∀ a : O, ‖star a‖ = ‖a‖)

include A nm ns in
theorem gram (hu : ‖u‖ = 1) (hj : ‖j‖ = 1) (hs : star j = -j) (x y : ℂ) :
    star (twist u j x) * twist u j y = twist 1 j (star x * y) := by
  have h (v : O) (hv : ‖v‖ = 1) : star v * v = 1 := by
    simpa [ns,hv] using A.normSquare (star v)
  have a := h u hu
  have b := h (u*j) (by rw [nm,hu,hj,one_mul])
  have c : star u * (u*j) = j := by simpa using A.cancel ((ns u).trans hu) j
  have d : star (u*j) * u = -j := by simpa [hs] using congrArg star c
  simp only [twist,LinearMap.coe_mk,AddHom.coe_mk,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,one_mul,conjugateAdd A,star_smul,star_trivial,
    leftAdd A,rightAdd A,smul_mul_assoc,mul_smul_comm,a,b,c,d]
  module

end EMG.Jordan.Albert
