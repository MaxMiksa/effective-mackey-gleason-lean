import EffectiveMackeyGleason.ComplexCharts
import EffectiveMackeyGleason.Invariant

noncomputable section
namespace EMG.MatrixSpace
open ComplexCharts Real Topology
open scoped Matrix.L2OpNorm InnerProductSpace ComplexConjugate

variable {T : Type*} [AddCommGroup T] [Module ℝ T] {M : Fields.Model T}

abbrev Ray (M : Fields.Model T) := {p // M.ray p}

variable (D : MatrixModel M)

def metric : MetricSpace (Ray M) :=
  MetricSpace.induced (fun p : Ray M => D.val p.val)
    (fun _ _ h => Subtype.ext (D.faithful h)) inferInstance

theorem inducing : letI := metric D
    IsInducing (fun p : Ray M => D.val p.val) := by
  letI := metric D
  exact ⟨rfl⟩

theorem outer_cont : Continuous outer := by
  apply continuous_matrix
  intro i j
  simp only [outer,Matrix.vecMulVec_apply]
  exact Continuous.mul (by fun_prop) (Complex.continuous_conj.comp (by fun_prop))

theorem compact : letI := metric D
    CompactSpace (Ray M) := by
  letI := metric D
  have eq : (fun p : Ray M => D.val p.val) '' Set.univ =
      outer '' Metric.sphere (0 : Space) 1 := by
    ext a
    constructor
    · rintro ⟨p,_,rfl⟩
      obtain ⟨x,hx,k⟩ := (D.rays _).mp p.property
      exact ⟨x,by simpa [Metric.mem_sphere] using hx,k.symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨ket D x,ket_unit D x (by simpa [Metric.mem_sphere] using hx)⟩,
        Set.mem_univ _,ket_val D x⟩
  constructor
  rw [(inducing D).isCompact_iff,eq]
  exact (isCompact_sphere _ _).image outer_cont

def L (p q : Ray M) := (D.val p.val * D.val q.val).trace.re

theorem trace_outer (x y : Space) :
    (outer x * outer y).trace = ⟪x,y⟫_ℂ * ⟪y,x⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    mul_comm]
  change (∑ i, ∑ j, x i * conj (x j) * (y j * conj (y i))) =
    (∑ i, x i * conj (y i)) * (∑ j, y j * conj (x j))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem overlap_outer {p q : Ray M} {x y : Space}
    (hp : D.val p.val = outer x) (hq : D.val q.val = outer y) :
    L D p q = ‖⟪x,y⟫_ℂ‖^2 := by
  unfold L
  rw [hp,hq,trace_outer,← inner_conj_symm y x,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem overlap_ket (x y : Space) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    L D ⟨ket D x,ket_unit D _ hx⟩ ⟨ket D y,ket_unit D _ hy⟩ = ‖⟪x,y⟫_ℂ‖^2 :=
  overlap_outer D (ket_val D x) (ket_val D y)

theorem symm (p q : Ray M) : L D p q = L D q p := by
  unfold L
  rw [Matrix.trace_mul_comm]

theorem range (p q : Ray M) : L D p q ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨x,hx,hp⟩ := (D.rays _).mp p.property
  obtain ⟨y,hy,hq⟩ := (D.rays _).mp q.property
  rw [overlap_outer D hp hq]
  have k := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hx,hy,one_mul] at k
  exact ⟨sq_nonneg _,by nlinarith [norm_nonneg (⟪x,y⟫_ℂ)]⟩

theorem cont : letI := metric D
    Continuous (Function.uncurry (L D)) := by
  letI := metric D
  have c := (inducing D).continuous
  exact Complex.continuous_re.comp
    (((c.comp continuous_fst).mul (c.comp continuous_snd)).matrix_trace)

def score (q : Ray M) : T →ₗ[ℝ] ℝ where
  toFun p := (D.val p * D.val q.val).trace.re
  map_add' p r := by rw [map_add,add_mul,Matrix.trace_add,Complex.add_re]
  map_smul' c p := by
    rw [map_smul,smul_mul_assoc,Matrix.trace_smul,Complex.smul_re]
    rfl

theorem normalized (q : Ray M) : score D q M.unit = 1 := by
  obtain ⟨x,hx,hq⟩ := (D.rays _).mp q.property
  change (D.val M.unit * D.val q.val).trace.re = _
  rw [D.unit,one_mul,hq,outer_trace,unit_inner hx,Complex.one_re]

theorem overlap (p q : Ray M) : score D q p.val = L D p q := rfl


theorem projection_error {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - ⟪x,y⟫_ℂ • x‖^2 = 1 - ‖⟪x,y⟫_ℂ‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (y - ⟪x,y⟫_ℂ • x)
  refine h.symm.trans ?_
  rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_sub_right,
    inner_smul_right,inner_smul_right,unit_inner hx,unit_inner hy,
    ← inner_conj_symm y x,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  ring

theorem unit (p q : Ray M) : L D p q = 1 ↔ p = q := by
  obtain ⟨x,hx,hp⟩ := (D.rays _).mp p.property
  constructor
  · intro h
    obtain ⟨y,hy,hq⟩ := (D.rays _).mp q.property
    rw [overlap_outer D hp hq] at h
    have k := projection_error hx hy
    rw [h,sub_self] at k
    have eq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp k))
    have ht : ‖⟪x,y⟫_ℂ‖ = 1 := by nlinarith [norm_nonneg ⟪x,y⟫_ℂ]
    have e : ket D (⟪x,y⟫_ℂ • x) = ket D x := phase (coordinates D) x hx _ ht
    apply Subtype.ext
    apply D.faithful
    rw [hp,hq,eq,← ket_val D (⟪x,y⟫_ℂ • x),e,ket_val]
  · rintro rfl
    rw [overlap_outer D hp hp,unit_inner hx,norm_one,one_pow]

theorem chord : letI := metric D
    ∀ p q : Ray M, √(1-L D p q) ≤ dist p q := by
  letI := metric D
  intro p q
  obtain ⟨x,hx,hp⟩ := (D.rays _).mp p.property
  obtain ⟨y,hy,hq⟩ := (D.rays _).mp q.property
  rw [overlap_outer D hp hq,← projection_error hx hy,sqrt_sq (norm_nonneg _),dist_comm]
  change ‖_‖ ≤ dist (D.val q.val) (D.val p.val)
  rw [dist_eq_norm,hp,hq]
  have h := ((coordinates D).op ((coordinates D).proj y) -
    (coordinates D).op ((coordinates D).proj x)).le_opNorm y
  rw [ContinuousLinearMap.sub_apply,(coordinates D).action _ hy,
    (coordinates D).action _ hx,unit_inner hy,one_smul,hy,mul_one] at h
  change ‖_‖ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (D.val (ket D y))) -
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (D.val (ket D x)))‖ at h
  rw [ket_val,ket_val,← map_sub,← map_sub] at h
  exact h

def rays : letI := metric D
    Invariant.Space (Ray M) := by
  letI := metric D
  exact ⟨L D,unit D,cont D⟩

end EMG.MatrixSpace
