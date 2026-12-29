import EffectiveMackeyGleason.CornerPriceModel
import EffectiveMackeyGleason.PeelingFit

/-! Binary expansion from a local halving rule, including a version
with support restrictions carried along the recursion. -/
noncomputable section
namespace EMG.CornerPrice
open Filter Topology Finset

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S U : X → Prop} {x : X}

theorem expansion (hx : U x) (bounded : ∀ y, U y → ‖y‖ ≤ 1)
    (unit : ∀ y, S y → ‖y‖ ≤ 1)
    (peel : ∀ y, U y → ∃ p z, S p ∧ U z ∧ y = (1/2 : ℝ) • (p + z)) :
    ∃ β : ℕ → X, (∀ n, S (β n)) ∧ HasSum (fun n => weight n • β n) x := by
  let Y := {y // U y}
  have h (y : Y) : ∃ p : X, ∃ z : Y, S p ∧ y.val = (1/2 : ℝ) • (p + z.val) := by
    obtain ⟨p,z,a,b,e⟩ := peel _ y.property
    exact ⟨p,⟨z,b⟩,a,e⟩
  choose digit advance hd he using h
  let r : ℕ → Y := Nat.rec (motive := fun _ => Y) ⟨x,hx⟩ (fun _ y => advance y)
  let β := fun n => digit (r n)
  refine ⟨β,fun n => hd _,?_⟩
  have sum (n : ℕ) :
      x - ∑ i ∈ range n, weight i • β i = ((1/2 : ℝ)^n) • (r n).val := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [sum_range_succ,← sub_sub,ih,he (r n),smul_smul,pow_succ,smul_add]
      change weight n • β n + weight n • (r (n + 1)).val - weight n • β n = _
      rw [add_sub_cancel_left]
      rfl
  have normSum : Summable (fun n => ‖weight n • β n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ weights.summable
    intro n
    have pos : 0 ≤ weight n := by unfold weight; positivity
    rw [norm_smul,Real.norm_of_nonneg pos]
    exact mul_le_of_le_one_right pos (unit _ (hd _))
  refine (hasSum_iff_tendsto_nat_of_summable_norm normSum).mpr ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  intro n
  rw [norm_sub_rev,sum,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (bounded _ (r n).property)

theorem spectral_digits (M : Spectrum X) (h : M.positive x) (b : ‖x‖ ≤ 1) :
    ∃ β : ℕ → X, (∀ n, M.proj (β n)) ∧ HasSum (fun n => weight n • β n) x := by
  apply expansion (U := fun y => M.positive y ∧ ‖y‖ ≤ 1) ⟨h,b⟩ (fun _ hy => hy.2)
    (fun _ hy => M.unit hy)
  intro y hy
  obtain ⟨p,z,hp,hz,bz,e⟩ := M.peel _ hy.1 hy.2
  exact ⟨p,z,hp,⟨hz,bz⟩,e⟩

/-- The convex extension needed for directional tests follows from the
same expansion; missing weight in a finite sum is assigned to zero. -/
theorem hull_of_digits (z : S 0) {β : ℕ → X} (h : ∀ n, S (β n))
    (sum : HasSum (fun n => weight n • β n) x) : Peeling.Hull S x := by
  let T := convexHull ℝ {y | S y}
  have base : (0:X) ∈ T := subset_convexHull ℝ _ z
  have step (i n : ℕ) : ∑ k ∈ range n, weight k • β (i + k) ∈ T := by
    induction n generalizing i with
    | zero => simpa using base
    | succ n ih =>
      rw [sum_range_succ']
      have e : (∑ k ∈ range n, weight (k + 1) • β (i + (k + 1))) =
          (1/2 : ℝ) • ∑ k ∈ range n, weight k • β ((i + 1) + k) := by
        rw [Finset.smul_sum]
        apply sum_congr rfl
        intro k _
        rw [smul_smul,show i + (k + 1) = i + 1 + k by omega,
          show weight (k+1) = (1/2 : ℝ) * weight k by unfold weight; ring]
      rw [e, Nat.add_zero,show weight 0 = 1/2 by norm_num [weight]]
      exact convex_convexHull ℝ _ (ih (i+1)) (subset_convexHull ℝ _ (h i))
        (by norm_num) (by norm_num) (by norm_num)
  apply mem_closure_of_tendsto sum.tendsto_sum_nat
  exact Eventually.of_forall fun n => by simpa using step 0 n

theorem spectral_hull (M : Spectrum X) (h : M.positive x) (b : ‖x‖ ≤ 1) :
    Peeling.Hull M.proj x := by
  obtain ⟨β,p,s⟩ := spectral_digits M h b
  exact hull_of_digits M.zero p s

end EMG.CornerPrice
