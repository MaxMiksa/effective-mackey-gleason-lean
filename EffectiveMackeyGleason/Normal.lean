import EffectiveMackeyGleason.Closure
import Mathlib.Analysis.Normed.Group.InfiniteSum

open Filter Topology
open scoped InnerProductSpace
namespace EMG.Normal
open EMG.Closure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A countable orthonormal basis, with completeness in the Hilbert space sense. -/
def CompleteONB (v : ℕ → H) : Prop :=
  Orthonormal ℂ v ∧ Dense (↑(Submodule.span ℂ (Set.range v)) : Set H)

theorem eventually_kill_span {v : ℕ → H} (hv : Orthonormal ℂ v)
    {x : H} (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    ∀ᶠ m in atTop, cofiniteTail v m x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact (eventually_gt_atTop j).mono fun _ h => cofiniteTail_kill hv h
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with m h k
    rw [map_add, h, k, zero_add]
  | smul a x _ hx =>
    filter_upwards [hx] with m h
    rw [map_smul, h, smul_zero]

theorem cofiniteTail_strong {v : ℕ → H} (hv : CompleteONB v) (x : H) :
    Tendsto (fun m => cofiniteTail v m x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (hv.2 x) ε hε
  filter_upwards [eventually_kill_span hv.1 hy] with m hm
  rw [dist_zero_right, ← sub_zero (cofiniteTail v m x), ← hm, ← map_sub]
  rw [dist_eq_norm] at hd
  exact ((cofiniteTail v m).le_of_opNorm_le
    (operator_projection_norm (cofinite_projection hv.1 m)) _).trans_lt (by rwa [one_mul])

/-- A uniform summable majorant lets us pass a null limit through a series. -/
theorem dominated_series_zero {f : ℕ → ℕ → ℂ} {b : ℕ → ℝ}
    (hb : Summable b) (h : ∀ m i, ‖f m i‖ ≤ b i)
    (hl : ∀ i, Tendsto (fun m => f m i) atTop (𝓝 0)) :
    Tendsto (fun m => ∑' i, f m i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_sum_nat_add b).eventually
    (gt_mem_nhds (half_pos hε))).exists
  have hs : Tendsto (fun m => ∑ i ∈ Finset.range k, f m i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum (f := fun i m => f m i) (a := fun _ => (0 : ℂ))
        (Finset.range k) (fun i _ => hl i))
  filter_upwards [Metric.tendsto_nhds.mp hs _ (half_pos hε)] with m hm
  have hf : Summable (f m) := hb.of_norm_bounded _ (h m)
  have ht := (summable_nat_add_iff k).mpr hf.norm
  have he := (norm_tsum_le_tsum_norm (f := fun i => f m (i+k)) ht).trans
    (ht.tsum_le_tsum (fun i => h m (i+k)) ((summable_nat_add_iff k).mpr hb))
  rw [dist_zero_right] at hm
  rw [dist_zero_right, ← hf.sum_add_tsum_nat_add k, ← add_halves ε]
  exact (norm_add_le _ _).trans_lt (add_lt_add hm (he.trans_lt hk))

/-- The test series is absolutely convergent even off the unit ball. -/
theorem test_summable (T : H →L[ℂ] H) {x y : ℕ → H}
    (hx : Summable (fun i => ‖x i‖ ^ 2)) (hy : Summable (fun i => ‖y i‖ ^ 2)) :
    Summable (fun i => ‖⟪x i, T (y i)⟫_ℂ‖) := by
  apply ((hx.add hy).mul_left ‖T‖).of_norm_bounded
  intro i
  rw [norm_norm]
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change _ ≤ ‖x i‖ ^ 2 + ‖y i‖ ^ 2
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]

/-- Ultraweak convergence to zero, tested against all pairs of square-summable
vector sequences. No restriction on the operator norms or the filter. -/
def UltraweakNull (F : Filter (H →L[ℂ] H)) : Prop :=
  ∀ x y : ℕ → H, Summable (fun i => ‖x i‖ ^ 2) → Summable (fun i => ‖y i‖ ^ 2) →
    Tendsto (fun T : H →L[ℂ] H => ∑' i, ⟪x i, T (y i)⟫_ℂ) F (𝓝 0)

/-- Normal real-linear functionals, by ultraweak continuity at zero.
All filters are tested, not merely sequences or decreasing projections. -/
def NormalDual (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Set ((H →L[ℂ] H) →L[ℝ] ℝ) :=
  {n | ∀ F, UltraweakNull F → Tendsto n F (𝓝 0)}

theorem zero_normal : 0 ∈ NormalDual H :=
  fun _ _ => tendsto_const_nhds

/-- In particular, real parts of all square-summable coefficient series
are normal, independently of the choice of orthonormal basis. -/
theorem series_normal {n : (H →L[ℂ] H) →L[ℝ] ℝ} {x y : ℕ → H}
    (hx : Summable (fun i => ‖x i‖ ^ 2)) (hy : Summable (fun i => ‖y i‖ ^ 2))
    (hn : ∀ T, n T = (∑' i, ⟪x i, T (y i)⟫_ℂ).re) : n ∈ NormalDual H := by
  intro F hF
  rw [show (⇑n) = _ from funext hn]
  simpa only [Function.comp_def, Complex.zero_re] using
    (Complex.continuous_re.tendsto 0).comp (hF x y hx hy)

theorem vectorForm_normal (x : H) : vectorForm x ∈ NormalDual H := by
  let u : ℕ → H := fun i => if i = 0 then x else 0
  have hu : Summable (fun i => ‖u i‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    simp [u, show i ≠ 0 by simpa using hi]
  apply series_normal hu hu
  intro T
  rw [tsum_eq_single 0]
  · simp [u, vectorForm_apply]
  · intro i hi
    simp [u, hi]

/-- Negative control: an omitted orthogonal unit vector gives a normal
state taking the value one on every tail. -/
theorem omitted_vector {v : ℕ → H} {x : H} (hx : ‖x‖ = 1)
    (ho : ∀ i, ⟪v i, x⟫_ℂ = 0) :
    vectorForm x ∈ NormalDual H ∧ StateOn (FormCone H) 1 (vectorForm x) ∧
      ¬ TailNull (cofiniteTail v) (vectorForm x) := by
  refine ⟨vectorForm_normal x, vector_state hx, fun hn => ?_⟩
  have he (m : ℕ) : vectorForm x (cofiniteTail v m) = 1 := by
    simp [vectorForm_apply, cofiniteTail_apply, ho, complex_self, hx]
  exact zero_ne_one (tendsto_nhds_unique hn
    (EventuallyEq.tendsto (Eventually.of_forall he)))

theorem contraction_strong_ultraweak {T : ℕ → H →L[ℂ] H}
    (hb : ∀ m, ‖T m‖ ≤ 1) (hs : ∀ x, Tendsto (fun m => T m x) atTop (𝓝 0)) :
    UltraweakNull (map T atTop) := by
  intro x y hx hy
  apply tendsto_map'
  apply dominated_series_zero (hx.add hy)
  · intro m i
    apply (norm_inner_le_norm _ _).trans
    have hy' := (T m).le_of_opNorm_le (hb m) (y i)
    rw [one_mul] at hy'
    apply (mul_le_mul_of_nonneg_left hy' (norm_nonneg (x i))).trans
    change _ ≤ ‖x i‖ ^ 2 + ‖y i‖ ^ 2
    nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]
  · intro i
    simpa only [inner_zero_right] using
      (tendsto_const_nhds (x := x i)).inner (𝕜 := ℂ) (hs (y i))

theorem cofiniteTail_ultraweak {v : ℕ → H} (hv : CompleteONB v) :
    UltraweakNull (map (cofiniteTail v) atTop) :=
  contraction_strong_ultraweak (fun m => operator_projection_norm (cofinite_projection hv.1 m))
    (cofiniteTail_strong hv)

theorem normal_tail_null {v : ℕ → H} (hv : CompleteONB v)
    {n : (H →L[ℂ] H) →L[ℝ] ℝ} (hn : n ∈ NormalDual H) :
    TailNull (cofiniteTail v) n :=
  tendsto_map'_iff.mp (hn _ (cofiniteTail_ultraweak hv))

/-- One compact-annihilating state works simultaneously at every scale.
Both error bounds are attained, over the full dual and the normal dual respectively. -/
theorem operator_obstruction {v : ℕ → H} (hv : CompleteONB v) :
    ∃ ω : (H →L[ℂ] H) →L[ℝ] ℝ, StateOn (FormCone H) 1 ω ∧
      (∀ x : H →L[ℂ] H, IsCompact (closure (x '' Metric.closedBall 0 1)) → ω x = 0) ∧
      (∀ n ∈ NormalDual H, (∀ x ∈ FormCone H, 0 ≤ n x ∧ n x ≤ ω x) → n = 0) ∧
      ∀ c : ℝ, IsLeast (Errors (OperatorProjections H) Set.univ
        (c • ω : (H →L[ℂ] H) →L[ℝ] ℝ)) 0 ∧
        IsLeast (Errors (OperatorProjections H) (NormalDual H)
          (c • ω : (H →L[ℂ] H) →L[ℝ] ℝ)) |c| := by
  obtain ⟨ω, hω, ht, _, hk⟩ := operator_singular_state hv.1
  have hp := cofinite_projection hv.1
  refine ⟨ω, hω, hk, fun _ hn => pure_singular hω ht
    (fun m => operator_complement_positive (hp m))
    operator_order_unit (normal_tail_null hv hn), fun c => ⟨?_, ?_⟩⟩
  · exact exact_dual_error _ ⟨_, hp 0⟩ _
  · exact scaled_normal_error _ _ (fun _ h => operator_projection_norm h)
      zero_normal hp (fun _ hn => normal_tail_null hv hn) hω.1 ht c

theorem exact_distances {v : ℕ → H} (hv : CompleteONB v) :
    ∃ ω : (H →L[ℂ] H) →L[ℝ] ℝ, StateOn (FormCone H) 1 ω ∧
      IsLeast (Errors (OperatorProjections H) Set.univ ω) 0 ∧
      IsLeast (Errors (OperatorProjections H) (NormalDual H) ω) 1 := by
  obtain ⟨ω, hω, _, _, h⟩ := operator_obstruction hv
  exact ⟨ω, hω, by simpa only [one_smul, abs_one] using h 1⟩

end EMG.Normal
