import EffectiveMackeyGleason.SharedHeight

/-! Absolute integrability at zero height and evaluation of the real marginal. -/
noncomputable section
namespace EMG.SharedLine
open MeasureTheory Set

variable {h : ℝ → ℝ} {B : ℝ}

theorem density_nonneg {u : ℝ} (hu : 0 < u) (v : ℝ) : 0 ≤ density v u := by
  unfold density weight
  positivity

theorem column_integrable (h : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    Integrable (fun v => triangle h v u) heights := by
  unfold triangle
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  unfold IntegrableOn heights
  rw [Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioc,max_eq_left hu.1.le,min_self]
  have c : ContinuousOn (fun v => density v u * h u) (Icc u 1) := by
    unfold density weight
    exact ((by fun_prop : ContinuousOn (fun v : ℝ => (3*v^2+1)/2) _).mul
      (continuousOn_const.div (continuousOn_id.pow 2)
        (fun v hv => pow_ne_zero _ (hu.1.trans_le hv.1).ne'))).mul continuousOn_const
  exact c.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem column_norm (h : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ v, ‖triangle h v u‖ ∂heights) = tail u * |h u| := by
  rw [← column (fun t => |h t|) hu]
  apply integral_congr_ae
  filter_upwards with v
  unfold triangle
  by_cases i : v ∈ Ioc u 1
  · rw [indicator_of_mem i,indicator_of_mem i,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (density_nonneg hu.1 v)]
  · rw [indicator_of_not_mem i,indicator_of_not_mem i,norm_zero]

theorem weighted_integrable (hm : Measurable h) (hb : ∀ u, |h u| ≤ B)
    {w : ℝ → ℝ} (cw : Continuous w) : Integrable (fun u => w u * h u) heights := by
  have i : Integrable w heights := cw.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simpa only [mul_comm] using i.bdd_mul hm.aestronglyMeasurable
    ⟨B,fun x => by rw [Real.norm_eq_abs]; exact hb x⟩

theorem triangle_integrable (hm : Measurable h) (hb : ∀ u, |h u| ≤ B) :
    Integrable (Function.uncurry (triangle h)) (heights.prod heights) := by
  have meas : Measurable (Function.uncurry (triangle h)) := by
    let s := {p : ℝ × ℝ | p.2 < p.1 ∧ p.1 ≤ 1}
    have ms : MeasurableSet s := (measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
    have m : Measurable (fun p : ℝ × ℝ => density p.1 p.2 * h p.2) := by
      unfold density weight
      fun_prop
    exact m.indicator ms
  apply (integrable_prod_iff' meas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with u hu
    exact column_integrable h hu
  · have i := weighted_integrable (w := tail) (h := fun u => |h u|)
      (continuous_abs.measurable.comp hm) (B := B) (fun u => by simpa using hb u) (by unfold tail; fun_prop)
    apply i.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with u hu
    exact (column_norm h hu).symm

theorem real_density (hm : Measurable h) (hb : ∀ u, |h u| ≤ B) :
    (∫ u, 4*u*h u ∂heights) + (∫ u, weight u*h u ∂heights) -
      2*(∫ v, ∫ u, triangle h v u ∂heights ∂heights) =
    (15/2)*(∫ u, u^2*h u ∂heights) - (3/2)*(∫ u, h u ∂heights) := by
  have i := weighted_integrable (w := fun u => 4*u) hm hb (by fun_prop)
  have j := weighted_integrable (w := weight) hm hb (by unfold weight; fun_prop)
  have k := weighted_integrable (w := tail) hm hb (by unfold tail; fun_prop)
  have l := weighted_integrable (w := fun u => u^2) hm hb (by fun_prop)
  have t : Integrable h heights := by
    simpa using weighted_integrable (w := fun _ => 1) hm hb continuous_const
  have ij : Integrable (fun u => 4*u*h u + weight u*h u) heights := i.add j
  rw [real_marginal (triangle_integrable hm hb),← integral_add i j,
    ← integral_const_mul,← integral_sub ij (k.const_mul _),
    ← integral_const_mul,← integral_const_mul,← integral_sub (l.const_mul _) (t.const_mul _)]
  apply integral_congr_ae
  filter_upwards with u
  unfold tail weight
  ring

variable {Y Ω Ω' E : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [AddCommGroup E] [Module ℝ E] {T : Y → Y → Y → Prop}
  {A : Y → E} {μ : Measure Ω} {ν : Measure Ω'}

/-- The frame laws below are raw marginals before changing the order
of integration. The two linear forms represent the uniform moment and
the squared-overlap moment on the ambient projective space. -/
theorem real_height_representation
    (law : ∀ (f : Y → ℝ) (C : ℝ), Measurable f → (∀ y, |f y| ≤ C) →
      ∃ U Q : E →ₗ[ℝ] ℝ, ∀ y, ∃ (F : Coupling T Ω) (G : Coupling T Ω') (g : ℝ → ℝ),
        Measurable g ∧ (∀ u, |g u| ≤ C) ∧
        (∫ u, g u ∂heights) = U (A y) ∧ (∫ u, u^2*g u ∂heights) = Q (A y) ∧
        F.mean μ f = f y - (∫ u, 4*u*g u ∂heights) ∧
        G.mean ν f = 2*(∫ v, ∫ u, triangle g v u ∂heights ∂heights) -
          (∫ u, weight u*g u ∂heights)) :
    Representation T A μ ν := by
  intro f C hm hb
  obtain ⟨U,Q,H⟩ := law f C hm hb
  refine ⟨(15/2:ℝ) • Q - (3/2:ℝ) • U,fun y => ?_⟩
  obtain ⟨F,G,g,mg,bg,a,b,i,j⟩ := H y
  have eq := real_density mg bg
  rw [a,b] at eq
  refine ⟨F,G,?_⟩
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,i,j]
  linarith

theorem complex_beta_identity (h : ℝ → ℝ) :
    2*(∫ u, 6*u*(1-u)*h u ∂heights) = 6*(∫ u, u*(2*(1-u))*h u ∂heights) := by
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  ring

theorem complex_height_representation
    (law : ∀ (f : Y → ℝ) (C : ℝ), Measurable f → (∀ y, |f y| ≤ C) →
      ∃ U Q : E →ₗ[ℝ] ℝ, ∀ y, ∃ (F : Coupling T Ω) (G : Coupling T Ω') (g : ℝ → ℝ),
        (∫ u, 2*(1-u)*g u ∂heights) = U (A y) ∧
        (∫ u, u*(2*(1-u))*g u ∂heights) = Q (A y) ∧
        F.mean μ f = f y + g 0 - 2*(∫ u, 6*u*(1-u)*g u ∂heights) ∧
        G.mean ν f = 3*(∫ u, 2*(1-u)*g u ∂heights) - g 0 -
          2*(∫ u, 6*u*(1-u)*g u ∂heights)) :
    Representation T A μ ν := by
  apply complex_representation
  intro f C hm hb
  obtain ⟨U,Q,H⟩ := law f C hm hb
  refine ⟨U,Q,fun y => ?_⟩
  obtain ⟨F,G,g,a,b,i,j⟩ := H y
  rw [complex_beta_identity,b] at i
  rw [a,complex_beta_identity,b] at j
  exact ⟨F,G,g 0,i,j⟩

end EMG.SharedLine
