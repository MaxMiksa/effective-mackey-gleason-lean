import EffectiveMackeyGleason.Tree
import EffectiveMackeyGleason.Proper
import EffectiveMackeyGleason.Linearization
import EffectiveMackeyGleason.Center

noncomputable section
namespace EMG
open Constants
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F μ : X → ℝ} {S : Spectrum X} {G B ε u : ℝ}

/-- Pairwise central cuts, with records only for the actual compressed defects. -/
def TreeInput (F : X → ℝ) (u : ℝ) :=
  ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∃ (n : ℕ) (E : Center.Blocks X n),
    n ≤ 2^depth * 2^(width^2) * (width+1)^(width+width^2) ∧ Center.LocalApprox E F u ∧
    ∀ i, Nonempty (Ledger.Tree (defect F (E.p i x) (E.p i y))
      (Center.cost (F ∘ E.p i)) u width bits)

structure MixedInput (F : X → ℝ) (u : ℝ) where
  blocks : Center.Blocks X 2
  localFit : Center.LocalApprox blocks F u
  finite : TreeInput (F ∘ blocks.p 0) u
  infinite : ProperInput (F ∘ blocks.p 1) u

theorem split_input (hb : 0 ≤ B) (hu : 0 ≤ u) (h : Homog F) (g : Growth F B)
    (w : MixedInput F u) : Nonempty (TypeSplit F u width slices) := by
  have grow (i : Fin 2) := growth_comp hb g (L := w.blocks.p i) (w.blocks.contract i)
  refine ⟨⟨w.blocks.p 0,w.blocks.p 1,?_,(proper_images (homog_comp h _) hb
    (grow 1) hu w.infinite).some,?_⟩⟩
  · apply Center.finiteTree (homog_comp h _) hb (grow 0) hu
    intro x y hx hy
    obtain ⟨n,E,cap,fit,t⟩ := w.finite x y hx hy
    exact ⟨n,E, by exact_mod_cast cap.trans slices_count,fit,
      fun i => Ledger.evaluate_fixed hu (t i).some⟩
  · intro x y hx hy
    have q := Center.glue w.blocks hu (J:=2) (by norm_num) w.localFit x y hx hy
    rw [Fin.sum_univ_two, ← sub_sub] at q
    norm_num at q
    exact q

theorem quantitative_lift (d : Data S μ B ε) (hg : 0 ≤ G)
    (w : MixedInput (lift S μ) (c G * ε)) :
    Homog (lift S μ) ∧ (∀ p, S.proj p → lift S μ p = μ p) ∧
    Growth (lift S μ) (2*B) ∧ MaxBound (lift S μ) (bw G * ε) := by
  have hu := mul_nonneg (c_pos hg).le d.error_nonneg
  have h := lift_homog d
  have g := lift_growth d
  have s := split_input (mul_nonneg (by norm_num) d.bound_nonneg) hu h g w
  refine ⟨h,fun _ hp => lift_proj d hp,g,?_⟩
  rw [bw,mul_assoc _ (c G) ε]
  exact bw_assembly h hu width_real slices_real s.some

def capacity := 4 / (32 * (1 - Real.sqrt 31 / 16))

theorem capacity_eq : 5 * 32 * capacity = kappa := by
  unfold capacity kappa
  rw [mul_comm (32:ℝ), ← div_div]
  ring

theorem linear_constant (rt : Routing X capacity) : Kzero X kappa := by
  rw [← capacity_eq]
  exact graph_kzero (div_nonneg (by norm_num) (mul_nonneg (by norm_num) kappa_den_pos.le)) rt

def Conclusion (S : Spectrum X) (μ : X → ℝ) (B ε C : ℝ) : Prop :=
  ∃ φ, Fits S μ φ (C*ε) ∧ ‖φ‖ ≤ 2*(B+C*ε)

theorem dual_assembly {C : ℝ} (d : Data S μ B ε) (hc : 0 ≤ C)
    (a : MaxBound (lift S μ) (C*ε)) (rt : Routing X capacity) :
    Conclusion S μ B ε (kappa*C) := by
  have hq := mul_nonneg hc d.error_nonneg
  obtain ⟨φ,hφ⟩ := (linear_constant rt).2 (lift_homog d) (lift_growth d) hq (max_to_quasi a hq)
  have hv := mul_nonneg kappa_pos.le hq
  have fit := restrict_fit d hφ hv
  unfold Conclusion
  rw [mul_assoc kappa C ε]
  exact ⟨φ,fit,fit_norm d hv fit⟩

theorem global_bound (d : Data S μ B ε) (hg : 0 ≤ G)
    (w : MixedInput (lift S μ) (c G * ε)) (rt : Routing X capacity) :
    Conclusion S μ B ε (effective G) :=
  dual_assembly d (bw_pos hg).le (quantitative_lift d hg w).2.2.2 rt

theorem infinite_bound_dual (d : Data S μ B ε) (hg : 0 ≤ G)
    (w : ProperInput (lift S μ) (c G * ε)) (rt : Routing X capacity) :
    Conclusion S μ B ε (infiniteEffective G) := by
  have ht := proper_lift (lift_homog d) (mul_nonneg (by norm_num) d.bound_nonneg)
    (lift_growth d) (mul_nonneg (c_pos hg).le d.error_nonneg) w
  unfold infiniteEffective
  rw [mul_assoc kappa]
  apply dual_assembly d (mul_nonneg (by norm_num) (c_pos hg).le) _ rt
  rwa [mul_assoc]

theorem uniform_lift (w : ∀ {μ B ε}, Data S μ B ε →
    Nonempty (MixedInput (lift S μ) (c G₁ * ε))) : LiftBound S (bw G₁) :=
  ⟨(bw_pos G₁_pos.le).le, fun {_ _ _} d => (quantitative_lift d G₁_pos.le (w d).some).2.2.2⟩

theorem uniform_equivalence (w : ∀ {μ B ε}, Data S μ B ε →
    Nonempty (MixedInput (lift S μ) (c G₁ * ε))) :
    (∃ Q, QG S Q) ↔ ∃ K, Kzero X K := qg_iff_kzero (uniform_lift w)

end EMG
