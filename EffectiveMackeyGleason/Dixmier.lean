import EffectiveMackeyGleason.ConvexCut
import EffectiveMackeyGleason.HalvingCut

noncomputable section
namespace EMG.TracialCut
open Operator Averaging Finset Compression

variable {A I : Type*} [CStarAlgebra A] {T : State A} {δ : ℝ}
  {s : Finset I} {a w : I → ℝ}

def test (T : State A) (s : Finset I) (a : I → ℝ) (p y : I → A) :=
  ∑ i ∈ s, a i * (2*(T.t (p i) - T.t (p i * y i)))

theorem hull_bound (p : I → A) (hp : ∀ i ∈ s, Projection (p i)) {C : ℝ}
    (b : ∀ u : unitary A, cost T s a p u.val ≤ C) {y : I → A}
    (hy : y ∈ convexHull ℝ (orbit p)) : test T s a p y ≤ C := by
  let K := {v : I → A | test T s a p v ≤ C}
  have convex : Convex ℝ K := by
    intro x hx y hy l r hl hr h
    change test T s a p x ≤ C at hx
    change test T s a p y ≤ C at hy
    change test T s a p _ ≤ C
    have e : test T s a p (l • x + r • y) = l * test T s a p x + r * test T s a p y := by
      rw [test,test,test,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply,Pi.smul_apply,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
      rw [show l = 1-r by linarith]
      ring
    rw [e]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hl)
      (mul_le_mul_of_nonneg_left hy hr)).trans (by rw [← add_mul,h,one_mul])
  apply convexHull_min (t:=K) _ convex hy
  rintro _ ⟨u,rfl⟩
  apply le_trans _ (b u)
  exact sum_le_sum fun i hi => by rw [unit_score T (hp i hi)]

variable [Fintype I]

theorem central_tuple (d : Dixmier T.t) (p : I → A) :
    (fun i => T.t (p i) • (1:A)) ∈ closure (convexHull ℝ (orbit p)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε h
  obtain ⟨v,hv,k⟩ := simultaneous T.t T.tr d p (half_pos h) univ
  refine ⟨v,hv,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos h).le).mpr
    (fun i => k i (mem_univ i))) (half_lt_self h)

theorem simultaneous_bound (d : Dixmier T.t) (p : I → A)
    (hp : ∀ i ∈ s, Projection (p i)) {C : ℝ}
    (b : ∀ u : unitary A, cost T s a p u.val ≤ C) :
    2 * (∑ i ∈ s, a i * (T.t (p i)*(1 - T.t (p i)))) ≤ C := by
  have c : Continuous (test T s a p) := by
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul (continuous_const.mul
      (continuous_const.sub (T.t.continuous.comp (continuous_const.mul (continuous_apply i)))))
  have h : test T s a p (fun i => T.t (p i) • (1:A)) ≤ C :=
    closure_minimal (fun _ hy => hull_bound p hp b hy) (isClosed_le c continuous_const)
      (central_tuple d p)
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum,test]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,mul_one,map_smul,smul_eq_mul]
  ring

theorem common_gain (dim : Dimension T δ) (d : Dixmier T.t) (sp : Spectral A)
    (p : I → A) (hp : ∀ i ∈ s, Projection (p i)) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∃ e, Projection e ∧ T.t e = δ ∧
      (∑ i ∈ s, a i * (T.t (p i)*(1 - T.t (p i)))) ≤ 64 * gain T s a p e := by
  let S := ∑ i ∈ s, a i * (T.t (p i)*(1 - T.t (p i)))
  have pos (e : A) (he : Projection e) : 0 ≤ gain T s a p e :=
    sum_nonneg fun i hi => mul_nonneg (ha i hi) (energy_nonneg T (hp i hi) he)
  by_cases hS : S ≤ 0
  · obtain ⟨e,he,t⟩ := dim.half
    exact ⟨e,he,t,hS.trans (mul_nonneg (by norm_num) (pos e he))⟩
  by_contra! bad
  have bound (x : A) (hx : Projection x) : cost T s a p x ≤ S / 16 := by
    obtain ⟨b,c,hb,tb,hc,tc,h⟩ := balanced_domination dim x hx
    have k : cost T s a p x ≤ 2 * (gain T s a p b + gain T s a p c) := by
      rw [cost,gain,gain,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_add,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h (p i) (hp i hi)) (ha i hi)
    have u : 64 * gain T s a p b < S := bad b hb tb
    have v : 64 * gain T s a p c < S := bad c hc tc
    linarith
  have upper : 2*S ≤ 16*(S/16) := simultaneous_bound d p hp (unit_bound T sp p ha bound)
  linarith

end EMG.TracialCut
