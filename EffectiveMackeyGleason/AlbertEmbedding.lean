import EffectiveMackeyGleason.AlbertProducts

/-! Extension of a chosen complex plane to all three positions. -/

noncomputable section
namespace EMG.Jordan.Albert.Chart

variable {Y O : Type*} [TopologicalSpace Y] [NormedAddCommGroup O] [InnerProductSpace ℝ O]
  [MulOneClass O] [StarMul O] [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

def reverseTwist (A : Composition O) (u j : O) : ℂ →ₗ[ℝ] O where
  toFun z := star (twist u j (star z))
  map_add' := by intros; rw [star_add,map_add,conjugateAdd A]
  map_smul' := by
    intro r z
    simp only [star_smul,star_trivial,map_smul,RingHom.id_apply]

def axes (g : Chart Y O) (A : Composition O) (i k : Fin 3) (t : Y) : ℂ →ₗ[ℝ] O :=
  let a := twist (g.u t) (g.j t)
  let b := twist 1 (g.j t)
  let c := reverseTwist A (g.u t) (g.j t)
  ![![a,b,c],![c,a,b],![b,c,a]] i k

variable (g : Chart Y O) (A : Composition O)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖)

omit [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem axes_self (i : Fin 3) (t : Y) : g.axes A i i t = twist (g.u t) (g.j t) := by
  fin_cases i <;> rfl

include nm ns in
theorem products (i : Fin 3) (t : Y) :
    let f := fun k => g.axes A i k t
    (∀ x y, star (f 2 x) * star (f 1 y) = f 0 (star x * star y)) ∧
    (∀ x y, star (f 0 x) * star (f 2 y) = f 1 (star x * star y)) ∧
    (∀ x y, star (f 1 x) * star (f 0 y) = f 2 (star x * star y)) := by
  let a := twist (g.u t) (g.j t)
  let b := twist 1 (g.j t)
  let c := reverseTwist A (g.u t) (g.j t)
  obtain ⟨hj,hs,hq⟩ := g.imag t
  have e (x y : ℂ) : star (c x) * star (b y) = a (star x * star y) := by
    change star (star (a (star x))) * star (twist 1 (g.j t) y) = _
    rw [star_star,twist_star A hs]
    exact action A (g.u t) hq _ _
  have f (x y : ℂ) : star (a x) * star (c y) = b (star x * star y) := by
    change star (a x) * star (star (a (star y))) = _
    rw [star_star]
    exact gram A nm ns (g.unit t) hj hs x (star y)
  have k (x y : ℂ) : star (b x) * star (a y) = c (star x * star y) := by
    change _ = star (a (star (star x * star y)))
    rw [star_mul,star_star,star_star,← star_mul]
    exact congrArg star (action A (g.u t) hq y x)
  fin_cases i
  · exact ⟨e,f,k⟩
  · exact ⟨k,e,f⟩
  · exact ⟨f,k,e⟩

variable [ContinuousMul O] [ContinuousStar O]

include nm ns in
omit [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [ContinuousStar O] in
theorem axes_norm (i k : Fin 3) (t : Y) (z : ℂ) : ‖g.axes A i k t z‖ = ‖z‖ := by
  let b : Chart Y O := ⟨ContinuousMap.const Y 1,g.j,fun _ => A.unit,g.imag⟩
  have e : ‖twist (g.u t) (g.j t) z‖ = ‖z‖ :=
    g.encode_norm A nm ns (ContinuousMap.const Y z) t
  have f : ‖twist 1 (g.j t) z‖ = ‖z‖ :=
    b.encode_norm A nm ns (ContinuousMap.const Y z) t
  have h : ‖reverseTwist A (g.u t) (g.j t) z‖ = ‖z‖ := by
    change ‖star (twist (g.u t) (g.j t) (star z))‖ = _
    rw [ns,← show ‖star z‖ = ‖z‖ from norm_star z]
    exact g.encode_norm A nm ns (ContinuousMap.const Y (star z)) t
  fin_cases i <;> fin_cases k <;> first | exact e | exact f | exact h

omit [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem axes_continuous (i k : Fin 3) (x : C(Y,ℂ)) :
    Continuous fun t => g.axes A i k t (x t) := by
  have e (v : C(Y,O)) (z : C(Y,ℂ)) : Continuous fun t => twist (v t) (g.j t) (z t) :=
    ((Complex.continuous_re.comp z.continuous).smul v.continuous).add
      ((Complex.continuous_im.comp z.continuous).smul (v.continuous.mul g.j.continuous))
  have h := (e g.u (⟨fun t => star (x t),x.continuous.star⟩ : C(Y,ℂ))).star
  fin_cases i <;> fin_cases k <;>
    first | exact e g.u x | exact e (ContinuousMap.const Y 1) x | exact h

def extend (i : Fin 3) : FieldSpace Y ℂ →ₗ[ℝ] FieldSpace Y O where
  toFun p := (p.1,fun k => ⟨fun t => g.axes A i k t (p.2 k t),g.axes_continuous A i k _⟩)
  map_add' p q := by
    refine Prod.ext rfl ?_
    funext k
    ext t
    exact map_add (g.axes A i k t) _ _
  map_smul' r p := by
    refine Prod.ext rfl ?_
    funext k
    ext t
    exact map_smul (g.axes A i k t) r _

include nm ns in
omit [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [ContinuousStar O] in
theorem axes_injective (i k : Fin 3) (t : Y) : Function.Injective (g.axes A i k t) := by
  intro x y e
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← g.axes_norm A nm ns i k t,map_sub,e,sub_self,norm_zero]

end EMG.Jordan.Albert.Chart
