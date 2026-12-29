import EffectiveMackeyGleason.RegularSupply
import EffectiveMackeyGleason.Charges
import EffectiveMackeyGleason.BalancedCharge

/-! Uniform approximation by additive set functions. -/

noncomputable section
namespace EMG.Boolean

open Finset LinearMap
open scoped Classical
open Charges (size size_add size_smul)

theorem family : Family := RegularGraph.unbounded_routing

universe u
variable {α : Type*} {f : Set α → ℝ} {ε : ℝ}

/-- Keeping the two list lengths separate gives the smaller cost when the
lengths agree. Empty lists and repeated sets are allowed. -/
theorem list_estimate {I J : Type u} [Fintype I] [Fintype J] (d : Almost f ε)
    (P : I → Set α) (Q : J → Set α) (h : ∀ a, count P a = count Q a) :
    |(∑ i, f (P i)) - ∑ j, f (Q j)| ≤
      (34 * (max (Fintype.card I) (Fintype.card J) : ℕ) +
        7 * (Fintype.card I + (Fintype.card J : ℝ))) * ε :=
  integer_budget family d P Q h _ (le_max_left _ _) (le_max_right _ _)

def characteristic (s : Set α) (x : α) : ℝ := if x ∈ s then 1 else 0

/-- The relation estimate controls the restriction to the kernel of the
indicator map. Extend that restriction with its original bound. -/
theorem indicator_correction (d : Almost f ε) :
    ∃ L : (Set α →₀ ℝ) →ₗ[ℝ] ℝ,
      (∀ x, Finsupp.linearCombination ℝ (characteristic (α := α)) x = 0 →
        L x = Finsupp.linearCombination ℝ f x) ∧
      ∀ x, |L x| ≤ 41 * ε * size x := by
  let T := Finsupp.linearCombination ℝ (characteristic (α := α))
  let F := Finsupp.linearCombination ℝ f
  let N := fun x : Set α →₀ ℝ => 41 * ε * size x
  have pos : 0 ≤ 41 * ε := mul_nonneg (by norm_num) d.pos
  have hom (r : ℝ) (hr : 0 < r) (x) : N (r • x) = r * N x := by
    unfold N
    rw [size_smul x r hr,mul_left_comm]
  have sub (x y) : N (x+y) ≤ N x + N y := by
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (size_add x y) pos
  have dom (x : (F.toPMap (ker T)).domain) : (F.toPMap (ker T)) x ≤ N x := by
    have hx : T x.val = 0 := x.property
    change F x.val ≤ _
    refine (le_abs_self _).trans ?_
    have bound := Charges.real_relation family d (fun p : ↥x.val.support => p.val)
      (fun p => x.val p.val) (fun a => by
        have k := congrFun hx a
        simp only [T,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,Pi.zero_apply,characteristic,mul_ite,mul_one,mul_zero] at k
        rw [← sum_attach x.val.support (fun p => if a ∈ p then x.val p else 0)] at k
        exact k)
    simp only [F,N,size,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    rw [← sum_attach x.val.support (fun p => x.val p * f p),
      ← sum_attach x.val.support (fun p => |x.val p|)]
    exact bound
  obtain ⟨L,hL,hb⟩ := exists_extension_of_le_sublinear (F.toPMap (ker T)) N hom sub dom
  refine ⟨L,fun x hx => hL ⟨x,hx⟩,fun x => abs_le.mpr ⟨?_,hb x⟩⟩
  have hn := hb (-x)
  have eq : size (-x) = size x := by simp [size,Finsupp.sum]
  unfold N at hn
  rw [map_neg,eq] at hn
  exact neg_le.mp hn

/-- A single finitely additive approximation on the full power set. -/
theorem additive_approximation (d : Almost f ε) :
    ∃ ν : Set α → ℝ, ν ∅ = 0 ∧
      (∀ s t, Disjoint s t → ν (s ∪ t) = ν s + ν t) ∧
      ∀ s, |f s - ν s| ≤ 41 * ε := by
  obtain ⟨L,hL,bound⟩ := indicator_correction d
  let T := Finsupp.linearCombination ℝ (characteristic (α := α))
  let F := Finsupp.linearCombination ℝ f
  let H := F - L
  let v := fun s : Set α => Finsupp.single s (1 : ℝ)
  have tv (s) : T (v s) = characteristic s := by simp [T,v,Finsupp.linearCombination_single]
  have fv (s) : F (v s) = f s := by simp [F,v,Finsupp.linearCombination_single]
  have agrees (x y) (h : T x = T y) : H x = H y := by
    have eq : L (x-y) = F (x-y) := hL _ (by change T (x-y) = 0; rw [map_sub,h,sub_self])
    rw [← sub_eq_zero,← map_sub]
    exact sub_eq_zero.mpr eq.symm
  refine ⟨fun s => H (v s),?_,?_,?_⟩
  · apply (agrees _ 0 ?_).trans (map_zero H)
    rw [tv,map_zero]
    ext x
    simp [characteristic]
  · intro s t h
    rw [← map_add]
    apply agrees
    rw [map_add,tv,tv,tv]
    ext x
    by_cases hs : x ∈ s
    · have ht : x ∉ t := Set.disjoint_left.mp h hs
      simp [characteristic,hs,ht]
    · simp [characteristic,hs]
  · intro s
    change |f s - (F (v s) - L (v s))| ≤ _
    rw [fv,sub_sub_cancel]
    have eq : size (v s) = 1 := by simp [size,v]
    simpa only [eq,mul_one] using bound (v s)

theorem difference_approximation (d : Almost f ε) :
    ∃ ν : (α → ℝ) →ₗ[ℝ] ℝ, ∀ p,
      |BalancedCharge.half f p - ν (BalancedCharge.delta p)| ≤ 24 * ε :=
  BalancedCharge.correction family d

end EMG.Boolean

namespace EMG.Charges

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Spectrum Y}

theorem additive_charge (hr : Fields.Refinable A) (o : OrthogonalSums A) : SharpCharge A :=
  sharp_charge Boolean.family hr o

theorem projection_fit (hr : Fields.Refinable A) (o : OrthogonalSums A) : Fields.BooleanFit A :=
  fit_of_graphs RegularGraph.mss hr o

theorem operator_charge {M : Type*} [CStarAlgebra M] (w : Operator.Model M)
    (hr : Fields.Refinable w.spectral) : SharpCharge w.spectral :=
  additive_charge hr (model_sums w)

theorem clopen_approximation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D : Spectrum C(X, ℝ)} (model : ClopenModel D) : SharpCharge D :=
  additive_charge (clopen_refinement model) (clopen_sums model)

end EMG.Charges

namespace EMG.Fields

variable {W Y T : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup T] [Module ℝ T]
    {S : Spectrum W} {A : Spectrum Y} {M : Model T} {C : Coordinates S A}
    {f : W → ℝ} {B ε G : ℝ}

/-- Refinement and orthogonality on the base suffice for the Boolean part
of the field estimate. -/
theorem fit_of_refinement (d : Data S f B ε) (hr : Refinable A)
    (o : Charges.OrthogonalSums A) (hs : ResidualFit S M f G)
    (hg : 0 ≤ G) (H : Geometry C M) : ∃ ψ, Fits S f ψ (Constants.boot G * ε) :=
  field_fit d (Charges.projection_fit hr o) hs hg H

end EMG.Fields
