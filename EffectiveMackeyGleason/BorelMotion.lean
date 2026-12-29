import EffectiveMackeyGleason.Invariant

noncomputable section
namespace EMG.Invariant
open TopologicalSpace Topology MeasureTheory Measure

variable {X : Type*} [MetricSpace X] [CompactSpace X] {P : Space X} {s : Set X}

theorem continuous_action (g : Motion P s) : Continuous (act g) :=
  eval.comp (continuous_const.prodMk continuous_id)

theorem action_dense_injective {D : Set X} (hd : Dense D) :
    Function.Injective (fun g : Motion P s => fun x : D => act g x.val) := by
  intro g h e
  have q : act g = act h :=
    hd.denseRange_val.equalizer (continuous_action g) (continuous_action h) e
  apply Subtype.ext
  exact Equiv.ext (fun x => congrFun q x)

instance second_countable : SecondCountableTopology (Motion P s) := by
  obtain ⟨D,hD,hd⟩ := exists_countable_dense X
  letI : Countable D := hD.to_subtype
  have hc : Continuous (fun g : Motion P s => fun x : D => act g x.val) :=
    continuous_pi fun x => eval_const x.val
  exact (hc.isClosedEmbedding (action_dense_injective hd)).isEmbedding.secondCountableTopology

theorem reverse_borel {f : Motion P s → ℝ} (hf : Measurable f)
    (hb : ∃ B, ∀ x, |f x| ≤ B) :
    (∫ g, f g⁻¹ ∂prob P s) = ∫ g, f g ∂prob P s := by
  let F := fun x y : Motion P s => f (y⁻¹*x)
  have hm : Measurable (Function.uncurry F) :=
    hf.comp (continuous_snd.inv.mul continuous_fst).measurable
  obtain ⟨B,hB⟩ := hb
  have hi : Integrable (Function.uncurry F) ((prob P s).prod (prob P s)) := by
    apply (integrable_const B).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact hB (z.2⁻¹*z.1)
  have k (x) : (∫ y, F x y ∂prob P s) = ∫ y, f y⁻¹ ∂prob P s := by
    rw [← integral_mul_left_eq_self (μ := prob P s) (F x) x]
    simp [F]
  have j (y) : (∫ x, F x y ∂prob P s) = ∫ x, f x ∂prob P s :=
    integral_mul_left_eq_self f y⁻¹
  have e := integral_integral_swap hi
  simp_rw [k,j] at e
  simpa using e

theorem right_borel {f : Motion P s → ℝ} (hf : Measurable f)
    (hb : ∃ B, ∀ x, |f x| ≤ B) (h : Motion P s) :
    (∫ g, f (g*h) ∂prob P s) = ∫ g, f g ∂prob P s := by
  have hm : Measurable (fun g => f (g*h)) :=
    hf.comp (continuous_id.mul continuous_const).measurable
  have hk : ∃ B, ∀ g, |f (g*h)| ≤ B := by
    obtain ⟨B,hB⟩ := hb
    exact ⟨B, fun g => hB (g*h)⟩
  rw [← reverse_borel hm hk, ← reverse_borel hf hb,
    ← integral_mul_left_eq_self (μ := prob P s) (fun g => f g⁻¹) h⁻¹]
  simp

end EMG.Invariant
end
