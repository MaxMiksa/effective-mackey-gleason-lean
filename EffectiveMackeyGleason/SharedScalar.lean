import EffectiveMackeyGleason.SharedComplex
import EffectiveMackeyGleason.SharedKernel
import EffectiveMackeyGleason.SharedCosts
import EffectiveMackeyGleason.SharpScalar

/-! From the shared-line laws to uniform rank-one relations. -/
noncomputable section
namespace EMG.SharedLine
open MeasureTheory Poles SharedCosts

variable {Y X E Ω Ω' : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [AddCommGroup E] [Module ℝ E] {P : Plane X} {T : Y → Y → Y → Prop}
  {A : Y → E} {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {f : Y → ℝ} {B e : ℝ}

theorem midpoint (G : Slices P T) (C : Completion T) (he : 0 ≤ e)
    (hb : ∀ y, |f y| ≤ B) (hd : difference T f (2*e)) :
    Measurable (mid f) ∧ (∀ y, |mid f y| ≤ B) ∧ difference T (mid f) (2*e) ∧
      ∀ y, |f y - mid f y| ≤ 15*e := by
  refine ⟨mid_measurable hb,mid_bound hb,mid_difference C hb hd (by positivity),fun y => ?_⟩
  linarith [mid_distance hb y,local_width G hd (by positivity) hb y]

theorem scalar_fit (b : Bool) (G : Slices P T) (C : Incidence T)
    (law : Representation T A μ ν) (he : 0 ≤ e)
    (hb : ∀ y, |f y| ≤ B) (hd : difference T f (2*e)) (hm : b = true → Measurable f) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ y, |f y - L (A y)| ≤ scalar b * e := by
  cases b
  · obtain ⟨m,h,d,k⟩ := midpoint G C.completion he hb hd
    obtain ⟨L,i⟩ := law.fit m h d
    refine ⟨L,fun y => ?_⟩
    apply (abs_sub_le _ (mid f y) _).trans
    norm_num [scalar]
    linarith [k y,i y]
  · obtain ⟨L,i⟩ := law.fit (hm rfl) hb hd
    exact ⟨L,fun y => by norm_num [scalar]; linarith [i y]⟩

omit [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem shared_of_pair (pair : ∀ z, ∃ d : ℝ, ∀ x y, T x y z → |f x + f y - d| ≤ e) :
    difference T f (2*e) := by
  intro x y z w n i j
  obtain ⟨d,h⟩ := pair n
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (h _ _ i),abs_le.mp (h _ _ j)]

variable {I : Type*} [Fintype I]

theorem scalar_relation (b : Bool) (G : Slices P T) (C : Incidence T)
    (law : Representation T A μ ν) (he : 0 ≤ e)
    (hb : ∀ y, |f y| ≤ B) (pair : ∀ z, ∃ d : ℝ, ∀ x y, T x y z → |f x + f y - d| ≤ e)
    (hm : b = true → Measurable f) :
    SharpScalar.Relation (I := I) A f (scalar b * e) := by
  obtain ⟨L,h⟩ := scalar_fit b G C law he hb (shared_of_pair pair) hm
  exact SharpScalar.relation_of_fit L h

open scoped Matrix.L2OpNorm

theorem real_relation [MeasurableSpace RealPlane.Ray] [BorelSpace RealPlane.Ray]
    {A : RealPlane.Ray → E} {f : RealPlane.Ray → ℝ} (b : Bool)
    (law : Representation (Frame RealPlane.plane.L) A μ ν) (he : 0 ≤ e)
    (hb : ∀ y, |f y| ≤ B)
    (pair : ∀ z, ∃ d : ℝ, ∀ x y, Frame RealPlane.plane.L x y z → |f x + f y - d| ≤ e)
    (hm : b = true → Measurable f) :
    SharpScalar.Relation (I := I) A f (scalar b * e) :=
  scalar_relation b (realSlices RealPlane.plane) (plane_incidence RealPlane.plane)
    law he hb pair hm

theorem complex_relation [MeasurableSpace Operator.Ray] [BorelSpace Operator.Ray]
    {A : Operator.Ray → E} {f : Operator.Ray → ℝ} (b : Bool)
    (law : Representation ComplexPlane.triple A μ ν) (he : 0 ≤ e)
    (hb : ∀ y, |f y| ≤ B)
    (pair : ∀ z : Operator.Ray, ∃ d : ℝ, ∀ x y : Operator.Ray,
      x.val + y.val + z.val = 1 → |f x + f y - d| ≤ e)
    (hm : b = true → Measurable f) :
    SharpScalar.Relation (I := I) A f (scalar b * e) := by
  letI := ComplexPlane.compact
  apply scalar_relation b ComplexPlane.slices ComplexPlane.incidence law he hb _ hm
  intro z
  obtain ⟨d,h⟩ := pair z
  exact ⟨d,fun x y i => h x y (ComplexPlane.sum i)⟩

end EMG.SharedLine
