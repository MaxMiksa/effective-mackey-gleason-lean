import EffectiveMackeyGleason.RealSlice
import EffectiveMackeyGleason.Operator
import EffectiveMackeyGleason.RealPlane
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace EMG.ComplexCharts
open scoped InnerProductSpace ComplexConjugate
open Real

abbrev Space := EuclideanSpace ℂ (Fin 3)

theorem unit_inner {x : Space} (hx : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,hx]
  simp

theorem norm_unit {x : Space} (hx : ⟪x,x⟫_ℂ = 1) : ‖x‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K] at hx
  change (‖x‖ : ℂ) ^ 2 = 1 at hx
  have h : ‖x‖ ^ 2 = 1 := by exact_mod_cast hx
  nlinarith [norm_nonneg x]

theorem normalize (x : Space) (h : x ≠ 0) :
    ‖((‖x‖ : ℂ)⁻¹) • x‖ = 1 := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

theorem third (x y : Space) :
    ∃ z : Space, ‖z‖ = 1 ∧ ⟪x,z⟫_ℂ = 0 ∧ ⟪y,z⟫_ℂ = 0 := by
  classical
  let s : Finset Space := {x,y}
  let W := Submodule.span ℂ (s : Set Space)
  have hs : s.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hW : Module.finrank ℂ W ≤ 2 :=
    (finrank_span_le_card (R := ℂ) (s : Set Space)).trans (by simpa using hs)
  have h := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace,Fintype.card_fin] at h
  haveI : Nontrivial ↥Wᗮ := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : ↥Wᗮ)
  have nz : (v : Space) ≠ 0 := fun he => hv (Subtype.ext he)
  have orth := (W.mem_orthogonal _).mp v.property
  refine ⟨_,normalize v nz,?_,?_⟩
  · rw [inner_smul_right, orth x (Submodule.subset_span (by simp [s])),mul_zero]
  · rw [inner_smul_right, orth y (Submodule.subset_span (by simp [s])),mul_zero]

theorem adjust (a : ℂ) : ∃ t : ℂ, ‖t‖ = 1 ∧ t*a = (‖a‖ : ℂ) := by
  by_cases h : a = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨(‖a‖ : ℂ) / a, ?_,div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self hn

theorem second (x y : Space) (hx : ‖x‖ = 1) (a : ℝ) (ha : ⟪x,y⟫_ℂ = a) :
    ∃ (b : ℝ) (z : Space), ‖z‖ = 1 ∧ ⟪x,z⟫_ℂ = 0 ∧
      (a : ℂ) • x + (b : ℂ) • z = y := by
  let v := y - (a : ℂ) • x
  have ho : ⟪x,v⟫_ℂ = 0 := by
    unfold v
    rw [inner_sub_right,inner_smul_right,unit_inner hx,ha,mul_one,sub_self]
  by_cases hv : v = 0
  · obtain ⟨z,hz,hxz,_⟩ := third x x
    exact ⟨0,z,hz,hxz,by simpa using (sub_eq_zero.mp hv).symm⟩
  refine ⟨‖v‖,_,normalize v hv,?_,?_⟩
  · rw [inner_smul_right,ho,mul_zero]
  · have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    rw [smul_inv_smul₀ hn]
    exact add_sub_cancel _ _

open RealPlane

structure Axes where
  x : Space
  y : Space
  z : Space
  hx : ‖x‖ = 1
  hy : ‖y‖ = 1
  hz : ‖z‖ = 1
  xy : ⟪x,y⟫_ℂ = 0
  xz : ⟪x,z⟫_ℂ = 0
  yz : ⟪y,z⟫_ℂ = 0

def embed (A : Axes) (v : Vec) : Space :=
  (v 0 : ℂ) • A.x + (v 1 : ℂ) • A.y + (v 2 : ℂ) • A.z

theorem embed_inner (A : Axes) (u v : Vec) :
    ⟪embed A u,embed A v⟫_ℂ = (dot u v : ℂ) := by
  simp only [embed,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,unit_inner A.hx,unit_inner A.hy,unit_inner A.hz,
    A.xy,A.xz,A.yz,inner_eq_zero_symm.mp A.xy,inner_eq_zero_symm.mp A.xz,
    inner_eq_zero_symm.mp A.yz,dot,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem embed_unit (A : Axes) (u : Vec) (hu : IsUnitVec u) : ‖embed A u‖ = 1 := by
  apply norm_unit
  rw [embed_inner,show dot u u = 1 from hu,Complex.ofReal_one]

theorem embed_neg (A : Axes) (u : Vec) : embed A (-u) = -embed A u := by
  simp only [embed,Pi.neg_apply,Complex.ofReal_neg,neg_smul]
  abel

theorem pair_axes (x y : Space) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ (A : Axes) (u v : Sphere) (t : ℂ), ‖t‖ = 1 ∧
      embed A u.val = x ∧ embed A v.val = t • y := by
  let a := ‖⟪x,y⟫_ℂ‖
  obtain ⟨t,ht,ht'⟩ := adjust ⟪x,y⟫_ℂ
  have ha : ⟪x,t • y⟫_ℂ = (a : ℂ) := by rw [inner_smul_right,ht']
  obtain ⟨b,w,hw,hxw,he⟩ := second x (t • y) hx a ha
  obtain ⟨z,hz,hxz,hwz⟩ := third x w
  let A : Axes := ⟨x,w,z,hx,hw,hz,hxw,hxz,hwz⟩
  let u : Vec := ![1,0,0]
  let v : Vec := ![a,b,0]
  have hu : IsUnitVec u := by simp [u,IsUnitVec,dot]
  have eu : embed A u = x := by simp [embed,A,u]
  have ev : embed A v = t • y := by simpa [embed,A,v] using he
  have hv : IsUnitVec v := by
    have h := embed_inner A v v
    rw [ev,unit_inner (by rw [norm_smul,ht,hy,one_mul])] at h
    exact Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact h.symm)
  exact ⟨A,⟨u,hu⟩,⟨v,hv⟩,t,ht,eu,ev⟩

variable {T : Type*} [AddCommGroup T] [Module ℝ T] {M : Fields.Model T}

/-- Coordinates of complex rays as rank-one operators. -/
structure Coordinates (M : Fields.Model T) where
  proj : Space → T
  op : T → Space →L[ℂ] Space
  inj : Set.InjOn op {p | M.ray p}
  ray : ∀ p, M.ray p ↔ ∃ x, ‖x‖ = 1 ∧ proj x = p
  action : ∀ x, ‖x‖ = 1 → ∀ v, op (proj x) v = ⟪x,v⟫_ℂ • x
  frame : ∀ x y z, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
    ⟪x,y⟫_ℂ = 0 → ⟪x,z⟫_ℂ = 0 → ⟪y,z⟫_ℂ = 0 → M.frame (proj x) (proj y) (proj z)

variable (C : Coordinates M)

theorem projected (x : Space) (hx : ‖x‖ = 1) : M.ray (C.proj x) :=
  (C.ray _).mpr ⟨x,hx,rfl⟩

theorem phase (x : Space) (hx : ‖x‖ = 1) (t : ℂ) (ht : ‖t‖ = 1) :
    C.proj (t • x) = C.proj x := by
  have h : ‖t • x‖ = 1 := by rw [norm_smul,ht,hx,one_mul]
  apply C.inj (projected C _ h) (projected C _ hx)
  ext v : 1
  rw [C.action _ h,C.action _ hx,inner_smul_left,smul_smul,
    mul_comm _ t,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,ht]
  simp

theorem residual_sq (A : Axes) (u v : Vec) (hu : IsUnitVec u) (hv : IsUnitVec v) :
    ‖embed A v - (dot u v : ℂ) • embed A u‖ ^ 2 = 1 - dot u v ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
    (embed A v - (dot u v : ℂ) • embed A u)
  refine h.symm.trans ?_
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,embed_inner,dot_symm v u,show dot u u = 1 from hu,
    show dot v v = 1 from hv,Complex.ofReal_one]
  ring

theorem chord (A : Axes) (u v : Vec) (hu : IsUnitVec u) (hv : IsUnitVec v) :
    √(1 - dot u v ^ 2) ≤ dist (C.op (C.proj (embed A u))) (C.op (C.proj (embed A v))) := by
  have xu := embed_unit A u hu
  have xv := embed_unit A v hv
  rw [dist_comm,dist_eq_norm,← residual_sq A u v hu hv,Real.sqrt_sq (norm_nonneg _)]
  have h := (C.op (C.proj (embed A v)) - C.op (C.proj (embed A u))).le_opNorm (embed A v)
  rw [ContinuousLinearMap.sub_apply,C.action _ xv,C.action _ xu,unit_inner xv,
    one_smul,embed_inner,xv,mul_one] at h
  exact h

def vector (p : Ray) : Vec := (exists_vector p).choose

theorem vector_unit (p : Ray) : IsUnitVec (vector p) :=
  (exists_vector p).choose_spec.choose

theorem vector_project (p : Ray) : project (vector p) (vector_unit p) = p :=
  (exists_vector p).choose_spec.choose_spec

def chart (A : Axes) (p : Ray) := C.proj (embed A (vector p))

theorem chart_project (A : Axes) (x : Vec) (hx : IsUnitVec x) :
    chart C A (project x hx) = C.proj (embed A x) := by
  unfold chart
  have h := (project_eq hx (vector_unit (project x hx))).mp (vector_project _).symm
  rcases h with h|h
  · rw [h]
  · rw [h,embed_neg]
    simpa using phase C _ (embed_unit A x hx) (-1) (by simp)

theorem chart_orth (A : Axes) {p q : Ray} (h : overlap p q = 0) :
    ⟪embed A (vector p), embed A (vector q)⟫_ℂ = 0 := by
  have k := overlap_project (vector_unit p) (vector_unit q)
  rw [vector_project,vector_project,h] at k
  rw [embed_inner,sq_eq_zero_iff.mp k.symm,Complex.ofReal_zero]

theorem chart_frame (A : Axes) (p q r : Ray) (h : Poles.Frame overlap p q r) :
    M.frame (chart C A p) (chart C A q) (chart C A r) :=
  C.frame _ _ _ (embed_unit A _ (vector_unit p)) (embed_unit A _ (vector_unit q))
    (embed_unit A _ (vector_unit r)) (chart_orth A h.1) (chart_orth A h.2.1) (chart_orth A h.2.2)

def metric : PseudoMetricSpace {x // M.ray x} :=
  PseudoMetricSpace.induced (fun p : {x // M.ray x} => C.op p.val) inferInstance

theorem charts_of_domination [PseudoMetricSpace {x // M.ray x}]
    (hd : ∀ p q : {x // M.ray x}, dist (C.op p.val) (C.op q.val) ≤ dist p q) :
    RealSlice.Charts M plane := by
  intro p q
  obtain ⟨x,hx,hp⟩ := (C.ray _).mp p.property
  obtain ⟨y,hy,hq⟩ := (C.ray _).mp q.property
  obtain ⟨A,u,v,t,ht,eu,ev⟩ := pair_axes x y hx hy
  refine ⟨chart C A,project u.val u.property,project v.val v.property,?_,?_,
    fun r => projected C _ (embed_unit A _ (vector_unit r)),chart_frame C A,?_⟩
  · rw [chart_project,eu,hp]
  · rw [chart_project,ev,phase C _ hy _ ht,hq]
  · apply le_trans _ (hd p q)
    change √(1 - overlap _ _) ≤ _
    rw [overlap_project]
    have h := chord C A u.val v.val u.property v.property
    rw [eu,ev,phase C _ hy _ ht,hp,hq] at h
    exact h

theorem charts : letI := metric C; RealSlice.Charts M plane := by
  letI := metric C
  exact charts_of_domination C (fun _ _ => le_rfl)

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def outer (x : Space) : Mat :=
  Matrix.vecMulVec (fun i => x i) (fun j => conj (x j))

theorem outer_self (x : Space) : (outer x).conjTranspose = outer x := by
  ext i j
  simp [outer, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]

theorem outer_action (x v : Space) : Matrix.toEuclideanLin (outer x) v = ⟪x,v⟫_ℂ • x := by
  ext i
  rw [Matrix.toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ j, x i * conj (x j) * v j) = (∑ j, v j * conj (x j)) * x i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem axes_orthonormal (A : Axes) : Orthonormal ℂ ![A.x,A.y,A.z] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [unit_inner A.hx,unit_inner A.hy,unit_inner A.hz,A.xy,A.xz,A.yz,
      inner_eq_zero_symm.mp A.xy,inner_eq_zero_symm.mp A.xz,inner_eq_zero_symm.mp A.yz]

theorem resolution (A : Axes) : outer A.x + outer A.y + outer A.z = 1 := by
  let b := OrthonormalBasis.mk (axes_orthonormal A)
    ((axes_orthonormal A).linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [finrank_euclideanSpace])).ge
  apply Matrix.toEuclideanLin.injective
  ext v : 1
  rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
    outer_action,outer_action,outer_action, Matrix.toEuclideanLin_apply,Matrix.one_mulVec]
  simpa [b,OrthonormalBasis.coe_mk,Fin.sum_univ_succ,add_assoc] using b.sum_repr' v

/-- A self-adjoint matrix realization. Frames are characterized only
by the unit sum of three rays. -/
structure MatrixModel (M : Fields.Model T) where
  val : T →ₗ[ℝ] Mat
  faithful : Function.Injective val
  full : ∀ a : Mat, a.conjTranspose = a → ∃ p, val p = a
  unit : val M.unit = 1
  rays : ∀ p, M.ray p ↔ ∃ x : Space, ‖x‖ = 1 ∧ val p = outer x
  frames : ∀ p q r, M.ray p → M.ray q → M.ray r → p + q + r = M.unit → M.frame p q r

variable (D : MatrixModel M)

def ket (x : Space) := (D.full _ (outer_self x)).choose

theorem ket_val (x : Space) : D.val (ket D x) = outer x :=
  (D.full _ (outer_self x)).choose_spec

theorem ket_unit (x : Space) (hx : ‖x‖ = 1) : M.ray (ket D x) :=
  (D.rays _).mpr ⟨x,hx,ket_val D x⟩

def coordinates : Coordinates M where
  proj := ket D
  op := fun p => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (D.val p))
  inj := fun _ _ _ _ h => D.faithful
    (Matrix.toEuclideanLin.injective (LinearMap.toContinuousLinearMap.injective h))
  ray := by
    intro p
    constructor
    · intro hp
      obtain ⟨x,hx,he⟩ := (D.rays _).mp hp
      exact ⟨x,hx,D.faithful ((ket_val D x).trans he.symm)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ket_unit D x hx
  action := by
    intro x _ v
    rw [ket_val]
    exact outer_action x v
  frame := by
    intro x y z hx hy hz hxy hxz hyz
    apply D.frames _ _ _ (ket_unit D x hx) (ket_unit D y hy) (ket_unit D z hz)
    apply D.faithful
    rw [map_add,map_add,ket_val,ket_val,ket_val,D.unit]
    exact resolution ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩

theorem matrix_charts : letI := metric (coordinates D); RealSlice.Charts M plane :=
  charts (coordinates D)

theorem action_mul (a b : Mat) (x : Space) :
    Matrix.toEuclideanLin (a*b) x = Matrix.toEuclideanLin a (Matrix.toEuclideanLin b x) := by
  simp only [Matrix.toEuclideanLin_apply,Equiv.apply_symm_apply,Matrix.mulVec_mulVec]

theorem outer_trace (x : Space) : (outer x).trace = ⟪x,x⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem outer_fixed {a : Mat} {x : Space} (h : Matrix.toEuclideanLin a x = x) :
    a * outer x = outer x := by
  apply Matrix.toEuclideanLin.injective
  ext v : 1
  rw [action_mul,outer_action,map_smul,h]

theorem outer_square {x : Space} (hx : ‖x‖ = 1) : outer x * outer x = outer x :=
  outer_fixed (by rw [outer_action,unit_inner hx,one_smul])

theorem trace_norm (a : Mat) :
    (a * a.conjTranspose).trace.re = ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem trace_faithful {a : Mat} (ha : a.conjTranspose = a) (he : a*a = a)
    (ht : a.trace = 0) : a = 0 := by
  have h := trace_norm a
  rw [ha,he,ht,Complex.zero_re] at h
  have rows := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg ‖a i j‖))).mp h.symm
  ext i j
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg ‖a i k‖)).mp (rows i (Finset.mem_univ _))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (row j (Finset.mem_univ _)))

theorem fixed_unit {a : Mat} (he : a*a = a) (ht : a.trace = 1) :
    ∃ x : Space, ‖x‖ = 1 ∧ Matrix.toEuclideanLin a x = x := by
  have hn : ∃ v, Matrix.toEuclideanLin a v ≠ 0 := by
    by_contra! h
    have eq : a = 0 := Matrix.toEuclideanLin.injective (by
      rw [map_zero]
      exact LinearMap.ext h)
    rw [eq,Matrix.trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨v,hv⟩ := hn
  refine ⟨_,normalize _ hv,?_⟩
  rw [map_smul,← action_mul,he]

theorem matrix_ray (a : Mat) :
    (IsSelfAdjoint a ∧ a*a = a ∧ a.trace = 1) ↔
      ∃ x : Space, ‖x‖ = 1 ∧ a = outer x := by
  constructor
  · rintro ⟨hs,he,ht⟩
    have ha : a.conjTranspose = a := hs
    obtain ⟨x,hx,hax⟩ := fixed_unit he ht
    have h := outer_fixed hax
    have h' := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul,outer_self,ha] at h'
    refine ⟨x,hx,sub_eq_zero.mp (trace_faithful ?_ ?_ ?_)⟩
    · rw [Matrix.conjTranspose_sub,ha,outer_self]
    · rw [sub_mul,mul_sub,mul_sub,he,h,h',outer_square hx,sub_self,sub_zero]
    · rw [Matrix.trace_sub,ht,outer_trace,unit_inner hx,sub_self]
  · rintro ⟨x,hx,rfl⟩
    exact ⟨outer_self x,outer_square hx,(outer_trace x).trans (unit_inner hx)⟩

theorem operator_vector (p : Operator.Ray) :
    ∃ x : Space, ‖x‖ = 1 ∧ p.val = outer x :=
  (matrix_ray p.val).mp p.property

open scoped Matrix.L2OpNorm

abbrev Hermitian := ↥(selfAdjoint Mat)

variable (S : Fields.Model Hermitian)

def standard (hu : S.unit.val = 1)
    (hr : ∀ p, S.ray p ↔ p.val * p.val = p.val ∧ p.val.trace = 1)
    (hf : ∀ p q r, S.ray p → S.ray q → S.ray r → p + q + r = S.unit → S.frame p q r) :
    MatrixModel S where
  val := { toFun := Subtype.val, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  faithful := fun _ _ h => Subtype.ext h
  full := fun a h => ⟨⟨a,h⟩,rfl⟩
  unit := hu
  rays := by
    intro p
    rw [hr,← matrix_ray]
    exact (and_iff_right p.property).symm
  frames := hf

/-- With the usual operator metric, only the model's identifications
of the identity, rays and frames are required. -/
theorem standard_charts (hu : S.unit.val = 1)
    (hr : ∀ p, S.ray p ↔ p.val * p.val = p.val ∧ p.val.trace = 1)
    (hf : ∀ p q r, S.ray p → S.ray q → S.ray r → p + q + r = S.unit → S.frame p q r) :
    RealSlice.Charts S plane := by
  apply charts_of_domination (coordinates (standard S hu hr hf))
  intro p q
  exact le_rfl

end EMG.ComplexCharts
