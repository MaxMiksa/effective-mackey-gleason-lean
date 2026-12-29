import EffectiveMackeyGleason.SharedGeometry
import EffectiveMackeyGleason.MatrixSpace
import EffectiveMackeyGleason.RayModulus

/-! The incidence and slice hypotheses for complex rank-one matrix projections. -/
noncomputable section
namespace EMG.SharedLine.ComplexPlane
open ComplexCharts RayModulus Operator
open scoped Matrix.L2OpNorm InnerProductSpace

def L (p q : Ray) : ℝ := (p.val * q.val).trace.re

theorem compact : CompactSpace Ray := by
  have eq : Subtype.val '' (Set.univ : Set Ray) = outer '' Metric.sphere (0 : Space) 1 := by
    ext a
    constructor
    · rintro ⟨p,_,rfl⟩
      obtain ⟨x,hx,k⟩ := operator_vector p
      exact ⟨x,by simpa [Metric.mem_sphere] using hx,k.symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨ray x (by simpa [Metric.mem_sphere] using hx),Set.mem_univ _,rfl⟩
  constructor
  have hi : Topology.IsInducing (fun p : Ray => p.val) := ⟨rfl⟩
  rw [hi.isCompact_iff]
  change IsCompact (Subtype.val '' (Set.univ : Set Ray))
  rw [eq]
  exact (isCompact_sphere _ _).image MatrixSpace.outer_cont

theorem cont : Continuous (Function.uncurry L) :=
  Complex.continuous_re.comp
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).matrix_trace)

theorem overlap {p q : Ray} {x y : Space} (a : p.val = outer x) (b : q.val = outer y) :
    L p q = ‖⟪x,y⟫_ℂ‖^2 := by
  rw [L,a,b,MatrixSpace.trace_outer,← inner_conj_symm y x,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem orth {p q : Ray} {x y : Space} (a : p.val = outer x) (b : q.val = outer y) :
    L p q = 0 ↔ ⟪x,y⟫_ℂ = 0 := by
  rw [overlap a b,sq_eq_zero_iff,norm_eq_zero]

theorem symm (p q : Ray) : L p q = L q p := by
  rw [L,L,Matrix.trace_mul_comm]

theorem proportional {p q : Ray} {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (a : p.val = outer x) (b : q.val = outer y) {t : ℂ} (e : y = t • x) : p = q := by
  have ht : ‖t‖ = 1 := by simpa [e,norm_smul,hx] using hy
  apply Subtype.ext
  rw [a,b,e,outer_phase _ _ ht]

theorem unit (p q : Ray) : L p q = 1 ↔ p = q := by
  obtain ⟨x,hx,a⟩ := operator_vector p
  constructor
  · intro h
    obtain ⟨y,hy,b⟩ := operator_vector q
    rw [overlap a b] at h
    have k := MatrixSpace.projection_error hx hy
    rw [h,sub_self] at k
    exact proportional hx hy a b (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp k)))
  · rintro rfl
    rw [overlap a a,unit_inner hx,norm_one,one_pow]

abbrev triple := Poles.Frame L

theorem sum {p q r : Ray} (h : triple p q r) : p.val + q.val + r.val = 1 := by
  obtain ⟨x,hx,a⟩ := operator_vector p
  obtain ⟨y,hy,b⟩ := operator_vector q
  obtain ⟨z,hz,c⟩ := operator_vector r
  rw [a,b,c]
  exact resolution ⟨x,y,z,hx,hy,hz,(orth a b).mp h.1,(orth a c).mp h.2.1,(orth b c).mp h.2.2⟩

theorem common (p q : Ray) : ∃ n, L p n = 0 ∧ L q n = 0 := by
  obtain ⟨x,hx,a⟩ := operator_vector p
  obtain ⟨y,hy,b⟩ := operator_vector q
  obtain ⟨z,hz,i,j⟩ := third x y
  have c : (ray z hz).val = outer z := rfl
  exact ⟨ray z hz,(orth a c).mpr i,(orth b c).mpr j⟩

theorem expand {x y z : Space} (h : outer x + outer y + outer z = 1) (v : Space) :
    ⟪x,v⟫_ℂ • x + ⟪y,v⟫_ℂ • y + ⟪z,v⟫_ℂ • z = v := by
  have i := congrArg (fun a : Mat => Matrix.toEuclideanLin a v) h
  dsimp only at i
  rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
    outer_action,outer_action,outer_action,Matrix.toEuclideanLin_apply,Matrix.one_mulVec] at i
  exact i

theorem normal_unique {p q r s n m : Ray} (i : triple p q n) (j : triple r s n)
    (ne : p ≠ r) (a : L p m = 0) (b : L r m = 0) : n = m := by
  obtain ⟨x,hx,px⟩ := operator_vector p
  obtain ⟨y,hy,qy⟩ := operator_vector q
  obtain ⟨z,hz,rz⟩ := operator_vector r
  obtain ⟨u,hu,nu⟩ := operator_vector n
  obtain ⟨v,hv,mv⟩ := operator_vector m
  have h := sum i
  rw [px,qy,nu] at h
  have uz := (orth nu rz).mp ((symm n r).trans j.2.1)
  have e := expand h z
  rw [uz,zero_smul,add_zero] at e
  have nonzero : ⟪z,y⟫_ℂ ≠ 0 := by
    intro k
    rw [inner_eq_zero_symm.mp k,zero_smul,add_zero] at e
    exact ne (proportional hx hz px rz e.symm)
  have t := expand h v
  rw [(orth px mv).mp a,zero_smul,zero_add] at t
  have zt := congrArg (fun w : Space => ⟪z,w⟫_ℂ) t
  dsimp only at zt
  rw [inner_add_right,inner_smul_right,inner_smul_right,inner_eq_zero_symm.mp uz,
    mul_zero,add_zero,(orth rz mv).mp b] at zt
  rw [(mul_eq_zero.mp zt).resolve_right nonzero,zero_smul,zero_add] at t
  exact proportional hu hv nu mv t.symm

theorem incidence : Incidence triple := by
  constructor
  · exact (isClosed_eq (cont.comp (continuous_fst.prodMk continuous_snd.fst))
      continuous_const).inter ((isClosed_eq (cont.comp
        (continuous_fst.prodMk continuous_snd.snd)) continuous_const).inter
        (isClosed_eq (cont.comp continuous_snd) continuous_const))
  · intro x y n i
    exact ⟨(symm _ _).trans i.1,i.2.2,i.2.1⟩
  · intro x y z n i j
    exact Subtype.ext (add_left_cancel (add_right_cancel ((sum i).trans (sum j).symm)))
  · intro a b
    obtain ⟨m,ha,hb⟩ := common a b
    obtain ⟨c,i,k⟩ := common a m
    obtain ⟨d,j,l⟩ := common b m
    exact ⟨c,d,m,⟨i,ha,(symm _ _).trans k⟩,⟨j,hb,(symm _ _).trans l⟩⟩
  · intro x y z w n c d m i j ne k l
    exact normal_unique i j ne k.2.1 l.2.1

theorem slice_overlap (A : Axes) (p q : RealPlane.Ray) :
    L (slice A p) (slice A q) = RealPlane.plane.L p q := by
  have eq := RealPlane.overlap_project (vector_unit p) (vector_unit q)
  rw [vector_project,vector_project] at eq
  rw [overlap (x := embed A (vector p)) (y := embed A (vector q)) rfl rfl,
    embed_inner,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact eq.symm

def slices : Slices RealPlane.plane triple where
  L := L
  cont := cont
  unit := unit
  through := by
    intro p q
    obtain ⟨A,u,v,i,j,_⟩ := through p q
    refine ⟨slice A,u,v,i,j,slice_overlap A,?_⟩
    intro x y z h
    simpa only [triple,Poles.Frame,slice_overlap] using h

end EMG.SharedLine.ComplexPlane
