import EffectiveMackeyGleason.Potentials
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
Real finite-product separation for the divergence in EMG.Potentials.
* General normed loads: norm closure, then signed path correction at positive slack.
* Dual loads: Hahn–Banach extension from gradients gives the endpoint directly.
* Proper primal spaces: the divergence image of the product ball is compact.
The corner corollaries leave the analytic corner data and scalar gap explicit.
-/

noncomputable section
namespace EMG.Separation
open Finset EMG.Potentials

variable {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l r : E → V} {d k : ℝ}

omit [NormedSpace ℝ X] in
theorem single_sum (x : V → X) : ∑ i, Pi.single i (x i) = x := by
  ext i
  simp [sum_apply, Pi.single_apply]

theorem product_dual (f : (V → X) →L[ℝ] ℝ) :
    ∃ ξ : V → X →L[ℝ] ℝ, ∀ x : V → X, f x = ∑ i, ξ i (x i) := by
  refine ⟨fun i => f.comp (ContinuousLinearMap.single ℝ (fun _ : V => X) i), fun x => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ← map_sum, single_sum]

def divLinear (l r : E → V) : (E → X) →ₗ[ℝ] (V → X) where
  toFun := divergence l r
  map_add' := by
    intro a b
    ext i
    simp only [Pi.add_apply, divergence, ite_add_zero, sum_add_distrib]
    abel
  map_smul' := by
    intro c a
    ext i
    simp [divergence, smul_sub, smul_sum, smul_ite]

def attainable (l r : E → V) (d : ℝ) : Set (V → X) :=
  divLinear l r '' Metric.closedBall 0 d

omit [Fintype V] in
theorem mem_attainable (hd : 0 ≤ d) (x : V → X) :
    x ∈ attainable l r d ↔ ∃ J : E → X, (∀ e, ‖J e‖ ≤ d) ∧ divergence l r J = x := by
  simp only [attainable, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg hd]
  rfl

/-- Separation yields norm closure, not necessarily attainment. -/
theorem closure_of_support (hd : 0 ≤ d) (x : V → X)
    (h : ∀ ξ : V → X →L[ℝ] ℝ, (∑ i, ξ i (x i)) ≤ d * variation l r ξ) :
    x ∈ closure (attainable l r d) := by
  have cv : Convex ℝ (attainable l r d : Set (V → X)) :=
    (convex_closedBall (0 : E → X) d).linear_image (divLinear (X := X) l r)
  apply Classical.byContradiction
  intro hn
  obtain ⟨f, b, upper, lower⟩ :=
    geometric_hahn_banach_closed_point cv.closure isClosed_closure hn
  obtain ⟨ξ, eq⟩ := product_dual f
  rw [eq] at lower
  refine (not_le.mpr lower) ((h ξ).trans ((divergence_support l r ξ hd).2 ?_))
  rintro _ ⟨J, hj, rfl⟩
  rw [← eq]
  exact (upper _ (subset_closure ((mem_attainable hd _).2 ⟨J, hj, rfl⟩))).le

theorem closure_of_poincare (hd : 0 ≤ d) (x : V → X)
    (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1)
    (p : ∀ ξ : V → X →L[ℝ] ℝ, radius ξ ≤ d * variation l r ξ) :
    x ∈ closure (attainable l r d) :=
  closure_of_support hd x fun ξ => (le_abs_self _).trans (dual_support ξ x zero unit (p ξ))

omit [DecidableEq V] in
theorem constant_of_gap [Nonempty V] (g : Gap l r k) (hk : 0 < k)
    (y : V → ℝ) (h : ∀ e, y (l e) = y (r e)) (i j : V) : y i = y j := by
  let m := (∑ v, y v) / Fintype.card V
  let z := fun v => y v - m
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have hz : ∑ v, z v = 0 := by
    simp [z, m, sum_sub_distrib, mul_div_cancel₀ _ hn.ne']
  have he (e : E) : z (l e) = z (r e) := by simp [z, h]
  have b := g z
  simp only [hz, he, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div,
    sub_zero, sum_const_zero] at b
  have small : (∑ v, z v ^ 2) ≤ 0 := nonpos_of_mul_nonpos_right b hk
  have eq (v : V) : z v = 0 := by
    have hv : z v ^ 2 ≤ 0 := le_trans
      (single_le_sum (f := fun w => z w ^ 2) (fun w _ => sq_nonneg _) (mem_univ v)) small
    nlinarith
  exact (sub_eq_zero.mp (eq i)).trans (sub_eq_zero.mp (eq j)).symm

/-- A signed path certificate: unit transport to a fixed root. -/
def Routed (l r : E → V) (o i : V) : Prop :=
  ∃ a : E → ℝ, divergence l r a = Pi.single i 1 - Pi.single o 1

omit [Fintype V] in
theorem edge_div [DecidableEq E] (l r : E → V) (e : E) :
    divergence l r (Pi.single e (1 : ℝ)) = Pi.single (l e) 1 - Pi.single (r e) 1 := by
  ext i
  have aux (u : E → V) :
      (∑ a, if u a = i then ((Pi.single e 1 : E → ℝ) a) else 0) =
      ((Pi.single (u e) 1 : V → ℝ) i) := by
    rw [Fintype.sum_eq_single e]
    · simp [Pi.single_apply, eq_comm]
    · intro a ha
      simp [Pi.single_apply, ha]
  simp only [divergence, aux, Pi.sub_apply]

omit [Fintype V] in
theorem routed_edge (l r : E → V) (o : V) (e : E) :
    Routed l r o (l e) ↔ Routed l r o (r e) := by
  classical
  let b : E → ℝ := Pi.single e 1
  let D : (E → ℝ) →ₗ[ℝ] V → ℝ := divLinear l r
  have hb : D b = Pi.single (l e) 1 - Pi.single (r e) 1 := edge_div l r e
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a - b, ?_⟩
    change D a = _ at ha
    change D (a - b) = _
    rw [map_sub, ha, hb]
    abel
  · rintro ⟨a, ha⟩
    refine ⟨a + b, ?_⟩
    change D a = _ at ha
    change D (a + b) = _
    rw [map_add, ha, hb]
    abel

theorem routed_of_gap (g : Gap l r k) (hk : 0 < k) (o i : V) : Routed l r o i := by
  classical
  letI : Nonempty V := ⟨o⟩
  have ho : Routed l r o o := ⟨0, by ext; simp [divergence]⟩
  have b := constant_of_gap g hk (fun v => if Routed l r o v then 1 else 0)
    (fun e => by simp only [routed_edge l r o e]) i o
  by_contra h
  simp [h, ho] at b

omit [Fintype V] in
theorem route_vector (o i : V) (a : E → ℝ)
    (ha : divergence l r a = Pi.single i 1 - Pi.single o 1) (x : X) :
    divergence l r (fun e => a e • x) = Pi.single i x - Pi.single o x := by
  ext v
  have eq : divergence l r (fun e => a e • x) v = divergence l r a v • x := by
    simp [divergence, sub_smul, sum_smul, ite_smul]
  rw [eq, ha]
  simp [Pi.single_apply, sub_smul, ite_smul]

/-- A graph-dependent bound is enough: the residual can be made arbitrarily small. -/
theorem repair_bound (o : V) (paths : ∀ i, Routed l r o i) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : V → X, ∑ i, y i = 0 →
      ∃ J : E → X, divergence l r J = y ∧ ∀ e, ‖J e‖ ≤ C * ‖y‖ := by
  unfold Routed at paths
  choose a ha using paths
  refine ⟨(∑ i, ‖a i‖) + 1, by positivity, fun y hy => ?_⟩
  let t := fun i e => a i e • y i
  refine ⟨∑ i, t i, ?_, fun e => ?_⟩
  · change divLinear l r (∑ i, t i) = _
    have ht (i : V) : divLinear l r (t i) = Pi.single i (y i) - Pi.single o (y i) :=
      route_vector o i _ (ha i) _
    rw [map_sum]
    simp only [ht, sum_sub_distrib, single_sum]
    have hz : (∑ i, Pi.single o (y i)) = (0 : V → X) := by
      ext v
      by_cases h : v = o <;> simp [sum_apply, Pi.single_apply, h, hy]
    rw [hz, sub_zero]
  · rw [sum_apply]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg y)))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    simp only [t, norm_smul]
    exact mul_le_mul (norm_le_pi_norm (a i) e) (norm_le_pi_norm y i)
      (norm_nonneg _) (norm_nonneg _)

theorem flow_eta_of_closure [Nonempty V] (g : Gap l r k) (hk : 0 < k)
    (hd : 0 ≤ d) (x : V → X) (zero : ∑ i, x i = 0)
    (hx : x ∈ closure (attainable l r d)) (η : ℝ) (hη : 0 < η) :
    ∃ J : E → X, (∀ e, ‖J e‖ ≤ d + η) ∧ divergence l r J = x := by
  let o := Classical.arbitrary V
  obtain ⟨C, hc, fixup⟩ := repair_bound (X := X) o (routed_of_gap g hk o)
  obtain ⟨z, hz, near⟩ := Metric.mem_closure_iff.mp hx (η/C) (div_pos hη hc)
  obtain ⟨A, ha, rfl⟩ := (mem_attainable hd z).mp hz
  rw [dist_eq_norm, div_eq_inv_mul, lt_inv_mul_iff₀ hc] at near
  obtain ⟨B, hb, small⟩ := fixup (x - divergence l r A) (by
    simp only [Pi.sub_apply, sum_sub_distrib, zero, divergence_zero, sub_zero])
  refine ⟨A + B, fun e => (norm_add_le _ _).trans
    (add_le_add (ha e) ((small e).trans near.le)), ?_⟩
  change divLinear l r (A + B) = _
  rw [map_add]
  change divergence l r A + divergence l r B = _
  rw [hb, add_sub_cancel]

theorem flow_eta [Nonempty V] (g : Gap l r k) (hk : 0 < k)
    (hd : 0 ≤ d) (x : V → X) (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1)
    (p : ∀ ξ : V → X →L[ℝ] ℝ, radius ξ ≤ d * variation l r ξ)
    (η : ℝ) (hη : 0 < η) :
    ∃ J : E → X, (∀ e, ‖J e‖ ≤ d + η) ∧ divergence l r J = x :=
  flow_eta_of_closure g hk hd x zero (closure_of_poincare hd x zero unit p) η hη

omit [Fintype V] [DecidableEq V] in
/-- Factor the load through the gradient range and extend it using
the weighted sum of edge norms. No compactness or reflexivity is required. -/
theorem extend_gradient (hd : 0 ≤ d) (D : (V → X) →ₗ[ℝ] (E → X))
    (F : (V → X) →ₗ[ℝ] ℝ) (h : ∀ y, |F y| ≤ d * ∑ e, ‖D y e‖) :
    ∃ G : (E → X) →ₗ[ℝ] ℝ, (∀ y, G (D y) = F y) ∧
      ∀ a, G a ≤ d * ∑ e, ‖a e‖ := by
  have well (x y : V → X) (eq : D x = D y) : F x = F y := by
    have t := h (x-y)
    simp only [map_sub, eq, sub_self, Pi.zero_apply, norm_zero, sum_const_zero,
      mul_zero, abs_nonpos_iff] at t
    exact sub_eq_zero.mp t
  have pre (a : LinearMap.range D) : ∃ y, D y = a.val := a.property
  choose u hu using pre
  let f : LinearMap.range D →ₗ[ℝ] ℝ :=
    { toFun := fun a => F (u a)
      map_add' := fun a b => by
        rw [← map_add]
        exact well _ _ (by rw [hu, map_add, hu, hu]; rfl)
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, ← map_smul]
        exact well _ _ (by rw [hu, map_smul, hu]; rfl) }
  let p : LinearPMap ℝ (E → X) ℝ := ⟨LinearMap.range D, f⟩
  let N := fun a : E → X => d * ∑ e, ‖a e‖
  have hom (c : ℝ) (hc : 0 < c) (a : E → X) : N (c • a) = c * N a := by
    simp only [N, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← mul_sum]
    ring
  have triangle (a b : E → X) : N (a + b) ≤ N a + N b := by
    unfold N
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => norm_add_le _ _) hd
  have bound (a : p.domain) : p a ≤ N a := by
    change F (u a) ≤ N a
    have b := (le_abs_self _).trans (h (u a))
    rw [hu] at b
    exact b
  obtain ⟨G, extn, le⟩ := exists_extension_of_le_sublinear p N hom triangle bound
  refine ⟨G, fun y => ?_, le⟩
  let a : LinearMap.range D := ⟨D y, y, rfl⟩
  exact (extn a).trans (well (u a) y (hu a))

/-- Read each edge of the extension as a bounded functional. -/
theorem edge_functionals (hd : 0 ≤ d) (G : (E → X) →ₗ[ℝ] ℝ)
    (le : ∀ a, G a ≤ d * ∑ e, ‖a e‖) :
    ∃ J : E → X →L[ℝ] ℝ, (∀ e, ‖J e‖ ≤ d) ∧ ∀ a : E → X, G a = ∑ e, J e (a e) := by
  classical
  let t := fun e => G.comp (LinearMap.single ℝ (fun _ : E => X) e)
  have upper (e : E) (x : X) : t e x ≤ d * ‖x‖ := by
    change G (Pi.single e x) ≤ _
    refine (le _).trans ?_
    rw [Fintype.sum_eq_single e]
    · simp
    · intro i hi
      simp [Pi.single_apply, hi]
  have b (e : E) (x : X) : ‖t e x‖ ≤ d * ‖x‖ := by
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, upper e x⟩
    have h := upper e (-x)
    rw [map_neg, norm_neg] at h
    exact neg_le.mp h
  refine ⟨fun e => (t e).mkContinuous d (b e),
    fun e => (t e).mkContinuous_norm_le hd (b e), fun a => ?_⟩
  change G a = ∑ e, G (Pi.single e (a e))
  rw [← map_sum, single_sum]

theorem predual_pairing (l r : E → V) (J : E → X →L[ℝ] ℝ) (ξ : V → X) :
    ∑ i, divergence l r J i (ξ i) = ∑ e, J e (ξ (l e) - ξ (r e)) := by
  have aux (a : E → V) :
      (∑ i, (∑ e, if a e = i then J e else 0) (ξ i)) = ∑ e, J e (ξ (a e)) := by
    have eval (i : V) (e : E) :
        (if a e = i then J e else 0) (ξ i) = if a e = i then J e (ξ i) else 0 := by
      split <;> simp
    simp only [ContinuousLinearMap.sum_apply, eval]
    rw [sum_comm]
    simp
  simp only [divergence, ContinuousLinearMap.sub_apply, sum_sub_distrib, aux, map_sub]

/-- Endpoint for dual-valued loads. The estimate tests only predual potentials. -/
theorem exact_of_predual_support (hd : 0 ≤ d) (x : V → X →L[ℝ] ℝ)
    (h : ∀ ξ : V → X, |∑ i, x i (ξ i)| ≤ d * variation l r ξ) :
    ∃ J : E → X →L[ℝ] ℝ, (∀ e, ‖J e‖ ≤ d) ∧ divergence l r J = x := by
  let D : (V → X) →ₗ[ℝ] (E → X) :=
    { toFun := fun ξ e => ξ (l e) - ξ (r e)
      map_add' := by intro a b; ext; simp only [Pi.add_apply]; abel
      map_smul' := by intro c a; ext; simp [smul_sub] }
  let F : (V → X) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ => ∑ i, x i (ξ i)
      map_add' := by intro a b; simp [sum_add_distrib]
      map_smul' := by intro c a; simp [mul_sum] }
  obtain ⟨G, eq, le⟩ := extend_gradient hd D F h
  obtain ⟨J, hj, rep⟩ := edge_functionals hd G le
  refine ⟨J, hj, ?_⟩
  have pairing (ξ : V → X) : ∑ i, divergence l r J i (ξ i) = ∑ i, x i (ξ i) :=
    (predual_pairing l r J ξ).trans ((rep (D ξ)).symm.trans (eq ξ))
  ext i v
  have test (y : V → X →L[ℝ] ℝ) :
      ∑ j, y j ((Pi.single i v : V → X) j) = y i v := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj'
      simp [Pi.single_apply, hj']
  exact (test _).symm.trans ((pairing (Pi.single i v)).trans (test _))

theorem flow_exact (hd : 0 ≤ d) (x : V → X →L[ℝ] ℝ)
    (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1)
    (p : ∀ ξ : V → X, radius ξ ≤ d * variation l r ξ) :
    ∃ J : E → X →L[ℝ] ℝ, (∀ e, ‖J e‖ ≤ d) ∧ divergence l r J = x :=
  exact_of_predual_support hd x fun ξ => (predual_load ξ x zero unit).trans (p ξ)

/-- When the primal ball is compact, norm separation already gives the endpoint. -/
theorem exact_of_proper [ProperSpace X] (hd : 0 ≤ d) (x : V → X)
    (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1)
    (p : ∀ ξ : V → X →L[ℝ] ℝ, radius ξ ≤ d * variation l r ξ) :
    ∃ J : E → X, (∀ e, ‖J e‖ ≤ d) ∧ divergence l r J = x := by
  have cont (u : E → V) (i : V) :
      Continuous (fun J : E → X => ∑ e, if u e = i then J e else 0) := by
    refine continuous_finset_sum _ fun e _ => ?_
    by_cases h : u e = i
    · simpa only [if_pos h] using (continuous_apply e : Continuous (fun J : E → X => J e))
    · simp only [if_neg h]
      exact continuous_const
  have hc : Continuous (divLinear (X := X) l r) :=
    continuous_pi fun i => (cont l i).sub (cont r i)
  have closed : IsClosed (attainable l r d : Set (V → X)) :=
    ((isCompact_closedBall (0 : E → X) d).image hc).isClosed
  apply (mem_attainable hd x).mp
  rw [← closed.closure_eq]
  exact closure_of_poincare hd x zero unit p

theorem exact_of_corners [Nonempty V] (g : Gap l r k) (hk : 0 < k)
    (x : V → X →L[ℝ] ℝ) (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1)
    {Y B H : ℕ → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedAddCommGroup (B j)]
    [∀ j, NormedSpace ℝ (B j)] [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℝ (H j)]
    (R : ∀ j, X → Y j) (T : ∀ j, Y j → X)
    (hr : ∀ j u v, ‖R j u - R j v‖ ≤ ‖u - v‖)
    (ht : ∀ j u v, ‖T j u - T j v‖ ≤ ‖u - v‖)
    (conv : ∀ u, Filter.Tendsto (fun j => T j (R j u)) Filter.atTop (nhds u))
    (ι : ∀ j, B j → Y j) (iso : ∀ j, Isometry (ι j)) (dense : ∀ j, DenseRange (ι j))
    (L : ∀ j, B j →ₗ[ℝ] H j) (S : ∀ j, B j → B j) (P : ∀ j, B j → ℝ)
    (a : ∀ j, Calculus (L j) (S j) (P j)) :
    ∃ J : E → X →L[ℝ] ℝ, (∀ e, ‖J e‖ ≤ 4/k) ∧ divergence l r J = x :=
  flow_exact (by positivity) x zero unit (fun ξ =>
    finite_corners g hk ξ R T hr ht (fun i => conv (ξ i)) ι iso dense L S P a)

theorem eta_of_corners [Nonempty V] (g : Gap l r k) (hk : 0 < k)
    (x : V → X) (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1)
    {Y B H : ℕ → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedAddCommGroup (B j)]
    [∀ j, NormedSpace ℝ (B j)] [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℝ (H j)]
    (R : ∀ j, (X →L[ℝ] ℝ) → Y j) (T : ∀ j, Y j → X →L[ℝ] ℝ)
    (hr : ∀ j u v, ‖R j u - R j v‖ ≤ ‖u - v‖)
    (ht : ∀ j u v, ‖T j u - T j v‖ ≤ ‖u - v‖)
    (conv : ∀ u, Filter.Tendsto (fun j => T j (R j u)) Filter.atTop (nhds u))
    (ι : ∀ j, B j → Y j) (iso : ∀ j, Isometry (ι j)) (dense : ∀ j, DenseRange (ι j))
    (L : ∀ j, B j →ₗ[ℝ] H j) (S : ∀ j, B j → B j) (P : ∀ j, B j → ℝ)
    (a : ∀ j, Calculus (L j) (S j) (P j)) (η : ℝ) (hη : 0 < η) :
    ∃ J : E → X, (∀ e, ‖J e‖ ≤ 4/k + η) ∧ divergence l r J = x :=
  flow_eta g hk (by positivity) x zero unit (fun ξ =>
    finite_corners g hk ξ R T hr ht (fun i => conv (ξ i)) ι iso dense L S P a) η hη

end EMG.Separation
