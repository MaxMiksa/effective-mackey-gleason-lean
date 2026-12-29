import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace EMG.Potentials
open Finset Filter
open scoped RealInnerProductSpace Topology

variable {H X : Type*} [NormedAddCommGroup H]
  [NormedAddCommGroup X]

/-- Algebraic sign test. No spectral basis and no commutation of u with v.
The sign s and Jordan parts p,m belong to the difference, not to u or v. -/
theorem sign_test {A : Type*} [Ring A] (τ : A →+ ℝ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (u v s p m : A)
    (parts : u-v = p-m) (left : s*(u-v) = p+m) (right : (u-v)*s = p+m) :
    τ (s*(u^2-v^2)) = τ ((u-v)^2) + 2*(τ (p*v) + τ (m*u)) := by
  have split : u^2-v^2 = u*(u-v)+(u-v)*v := by
    rw [sq, sq, mul_sub, sub_mul]
    abel
  have algebra : (p+m)*u + (p+m)*v =
      (u-v)^2 + (p*v+m*u) + (p*v+m*u) := by
    rw [sq, congrArg (fun x => x*(u-v)) parts]
    simp only [add_mul, sub_mul, mul_sub]
    abel
  rw [split, mul_add, map_add, ← mul_assoc, cyc (s*u), ← mul_assoc, right,
    ← mul_assoc s, left, ← map_add, algebra, map_add, map_add, map_add]
  ring

/-- Positive square-root estimate after testing by the sign of the difference.
The two nonnegative remainders are traces of products of positive elements. -/
theorem positive_root (u v : H) (D a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (test : ‖u - v‖ ^ 2 + 2 * (a + b) ≤ D) : ‖u - v‖ ^ 2 ≤ D := by
  linarith

/-- One compressed block: w is the compressed root, t the off-diagonal block. -/
theorem root_block (u v w t : H) (D α β : ℝ)
    (split : ‖u - v‖ ^ 2 = ‖u - w‖ ^ 2 + α + ‖t‖ ^ 2)
    (off : ‖t‖ ^ 2 ≤ α) (compressed : ‖u - w‖ ^ 2 ≤ D + β + ‖t‖ ^ 2) :
    ‖u - v‖ ^ 2 ≤ D + β + 3 * α := by
  linarith

theorem root_blocks (p q u v : H) (D A B α β : ℝ)
    (pinch : A + B ≤ D) (pos : ‖p - u‖ ^ 2 ≤ A + β + 3 * α)
    (neg : ‖q - v‖ ^ 2 ≤ B + α + 3 * β) :
    ‖p - u‖ ^ 2 + ‖q - v‖ ^ 2 ≤ D + 4 * (α + β) := by
  linarith

variable [InnerProductSpace ℝ H]

/-- Pinching is the average of the identity and an isometry. -/
theorem pinch_average (x y a b : X) (hy : ‖y‖ = ‖x‖)
    (blocks : 2 * (‖a‖ + ‖b‖) = ‖x + y‖) : ‖a‖ + ‖b‖ ≤ ‖x‖ := by
  linarith [norm_add_le x y]

theorem root_cross (x y : H) : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real] at h
  linarith

theorem signed_mass (p q : H) (hpq : ⟪p, q⟫ = 0) :
    ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  rw [norm_sub_sq_real, hpq]
  ring

/-- Averaging both pinches and accounting for the two mixed terms. -/
theorem signed_root (p q u v : H) (D α β γ δ : ℝ)
    (h₁ : ⟪p, q⟫ = 0) (h₂ : ⟪u, v⟫ = 0)
    (ab : ‖p - u‖ ^ 2 + ‖q - v‖ ^ 2 ≤ D + 4 * (α + β))
    (ba : ‖u - p‖ ^ 2 + ‖v - q‖ ^ 2 ≤ D + 4 * (γ + δ))
    (test : α + β + (γ + δ) ≤ D)
    (pv : 2 * ⟪p, v⟫ ≤ γ + β) (qu : 2 * ⟪q, u⟫ ≤ α + δ) :
    ‖(p - q) - (u - v)‖ ^ 2 ≤ 4 * D := by
  rw [norm_sub_rev u, norm_sub_rev v] at ba
  rw [norm_sub_sq_real, signed_mass _ _ h₁, signed_mass _ _ h₂, inner_sub_left,
    inner_sub_right, inner_sub_right]
  rw [norm_sub_sq_real, norm_sub_sq_real] at ab ba
  linarith

variable {V E : Type*} [Fintype V] [Fintype E]

def cost (ξ : V → X) (c : X) : ℝ := ∑ i, ‖ξ i - c‖
def variation (l r : E → V) (ξ : V → X) : ℝ := ∑ e, ‖ξ (l e) - ξ (r e)‖
def radius (ξ : V → X) : ℝ := ⨅ c, cost ξ c

theorem cost_bdd (ξ : V → X) : BddBelow (Set.range (cost ξ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact sum_nonneg fun _ _ => norm_nonneg _

theorem radius_le (ξ : V → X) (c : X) : radius ξ ≤ cost ξ c :=
  ciInf_le (cost_bdd ξ) c

/-- Scalar Poincaré inequality, with the constant mode removed. -/
def Gap (l r : E → V) (k : ℝ) : Prop :=
  ∀ y : V → ℝ, k * ((∑ i, y i ^ 2) - (∑ i, y i) ^ 2 / Fintype.card V) ≤
    ∑ e, (y (l e) - y (r e)) ^ 2

theorem gap_finite {l r : E → V} {k : ℝ} (g : Gap l r k)
    [FiniteDimensional ℝ H] (y : V → H) :
    k * ((∑ i, ‖y i‖ ^ 2) - ‖∑ i, y i‖ ^ 2 / Fintype.card V) ≤
      ∑ e, ‖y (l e) - y (r e)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ H
  have parseval (x : H) : (∑ j, ⟪b j, x⟫ ^ 2) = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner x
  have h := sum_le_sum (s := univ) fun j _ => g (fun i => ⟪b j, y i⟫)
  simp only [← inner_sub_right, ← inner_sum, ← mul_sum, sum_sub_distrib, ← sum_div] at h
  rw [sum_comm, sum_comm (f := fun j e => ⟪b j, y (l e) - y (r e)⟫ ^ 2)] at h
  simpa only [parseval] using h

theorem gap_hilbert {l r : E → V} {k : ℝ} (g : Gap l r k) (y : V → H) :
    k * ((∑ i, ‖y i‖ ^ 2) - ‖∑ i, y i‖ ^ 2 / Fintype.card V) ≤
      ∑ e, ‖y (l e) - y (r e)‖ ^ 2 := by
  let W := Submodule.span ℝ (Set.range y)
  let z : V → W := fun i => ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  letI : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range y)
  have h := gap_finite g z
  simpa only [Submodule.coe_norm, Submodule.coe_sum, Submodule.coe_sub, z] using h


/-- Integrate a square-root modulus without a singular derivative at 0:
use t = s² and compare with a cubic. -/
theorem descent_curve (f d : ℝ → ℝ) (a n : ℝ)
    (diff : ∀ t, HasDerivAt f (d t) t)
    (bound : ∀ s : ℝ, 0 ≤ s → d (s ^ 2) ≤ -(3/2) * a + 3*n*s)
    (s : ℝ) (hs : 0 < s) :
    f (s ^ 2) ≤ f 0 - 3/2 * a * s ^ 2 + 2*n*s ^ 3 := by
  let F := fun x : ℝ => f (x ^ 2) + 3/2*a*x^2 - 2*n*x^3
  let D := fun x : ℝ => d (x ^ 2) * (2*x) + 3/2*a*(2*x) - 2*n*(3*x^2)
  have h (x : ℝ) : HasDerivAt F (D x) x := by
    have h₂ : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).pow 2
    have h₃ : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by
      simpa using (hasDerivAt_id' x).pow 3
    exact (((diff (x^2)).comp x h₂).add (h₂.const_mul (3/2*a))).sub (h₃.const_mul (2*n))
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope F D hs
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  have hd : D x ≤ 0 := by
    unfold D
    linarith [mul_le_mul_of_nonneg_right (bound x hx.1.le) hx.1.le]
  rw [eq, sub_zero, div_le_iff₀ hs] at hd
  simp [F] at hd
  linarith

def energy (P : X → ℝ) (ξ : V → X) (c : X) : ℝ := ∑ i, P (ξ i - c)
def residual (S : X → H) (ξ : V → X) (c : X) : H := ∑ i, S (ξ i - c)


variable [NormedSpace ℝ X]

/-- J views bounded densities in their L² norm; S takes values in the same
bounded space. Only individual directional derivatives are required. -/
structure Calculus (J : X →ₗ[ℝ] H) (S : X → X) (P : X → ℝ) : Prop where
  dominates : ∀ x, ‖x‖ ≤ ‖J x‖
  mass : ∀ x, ‖J (S x)‖ ^ 2 = ‖x‖
  modulus : ∀ x y, ‖J (S x) - J (S y)‖ ^ 2 ≤ 4 * ‖x - y‖
  positive : ∀ x, 0 ≤ P x
  deriv : ∀ x h : X, ∀ t : ℝ, HasDerivAt (fun u : ℝ => P (x - u • h))
    (-(3/2) * ⟪J (S (x - t • h)), J h⟫) t

/-- Local trace data for the positive and negative compressions. -/
structure Block (u v : H) (D α β : ℝ) where
  w : H
  t : H
  split : ‖u - v‖ ^ 2 = ‖u - w‖ ^ 2 + α + ‖t‖ ^ 2
  off : ‖t‖ ^ 2 ≤ α
  A : ℝ
  B : ℝ
  posA : 0 ≤ A
  posB : 0 ≤ B
  test : ‖u - w‖ ^ 2 + 2*(A+B) ≤ D + β + ‖t‖ ^ 2

omit [InnerProductSpace ℝ H] in
theorem block_of_sign {A : Type*} [Ring A] (τ : A →+ ℝ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (u v s p m : A)
    (parts : u-v = p-m) (left : s*(u-v) = p+m) (right : (u-v)*s = p+m)
    (x y w t : H) (D α β : ℝ)
    (split : ‖x - y‖ ^ 2 = ‖x - w‖ ^ 2 + α + ‖t‖ ^ 2)
    (off : ‖t‖ ^ 2 ≤ α) (identify : τ ((u-v)^2) = ‖x-w‖^2)
    (pos : 0 ≤ τ (p*v)) (neg : 0 ≤ τ (m*u))
    (dual : τ (s*(u^2-v^2)) ≤ D + β + ‖t‖^2) :
    Nonempty (Block x y D α β) := by
  rw [sign_test τ cyc u v s p m parts left right, identify] at dual
  exact ⟨⟨w, t, split, off, _, _, pos, neg, dual⟩⟩

omit [InnerProductSpace ℝ H] in
theorem block_estimate {u v : H} {D α β : ℝ} (b : Block u v D α β) :
    ‖u - v‖ ^ 2 ≤ D + β + 3 * α :=
  root_block u v b.w b.t D α β b.split b.off
    (positive_root u b.w _ _ _ b.posA b.posB b.test)

/-- Positive and negative compressions for one support cut. -/
structure Cuts (p q u v : H) (D : ℝ) where
  A : ℝ
  B : ℝ
  α : ℝ
  β : ℝ
  pinch : A + B ≤ D
  pos : Block p u A α β
  neg : Block q v B β α

omit [InnerProductSpace ℝ H] in
theorem cut_estimate {p q u v : H} {D : ℝ} (c : Cuts p q u v D) :
    ‖p - u‖ ^ 2 + ‖q - v‖ ^ 2 ≤ D + 4*(c.α+c.β) :=
  root_blocks p q u v D c.A c.B c.α c.β c.pinch (block_estimate c.pos) (block_estimate c.neg)

/-- Mixed traces are represented by pairs of Hilbert vectors. -/
theorem calculus_of_cuts (J : X →ₗ[ℝ] H) (S : X → X) (P : X → ℝ)
    (p q : X → H) (dom : ∀ x, ‖x‖ ≤ ‖J x‖)
    (split : ∀ x, J (S x) = p x - q x) (orth : ∀ x, ⟪p x, q x⟫ = 0)
    (mass : ∀ x, ‖p x‖^2 + ‖q x‖^2 = ‖x‖)
    (cuts : ∀ x y, Cuts (p x) (q x) (p y) (q y) ‖x-y‖)
    (test : ∀ x y, (cuts x y).α + (cuts x y).β + ((cuts y x).α + (cuts y x).β) ≤ ‖x-y‖)
    (mixed : ∀ x y, ∃ a b : H, ⟪p x, q y⟫ = ⟪a, b⟫ ∧
      ‖a‖^2 = (cuts y x).α ∧ ‖b‖^2 = (cuts x y).β)
    (positive : ∀ x, 0 ≤ P x)
    (deriv : ∀ x h : X, ∀ t : ℝ, HasDerivAt (fun u : ℝ => P (x - u • h))
      (-(3/2) * ⟪J (S (x - t • h)), J h⟫) t) : Calculus J S P := by
  refine ⟨dom, fun x => ?_, fun x y => ?_, positive, deriv⟩
  · rw [split, signed_mass _ _ (orth x), mass]
  · have cross (i j : X) : 2 * ⟪p i, q j⟫ ≤ (cuts j i).α + (cuts i j).β := by
      obtain ⟨a, b, eq, ha, hb⟩ := mixed i j
      rw [eq, ← ha, ← hb]
      exact root_cross _ _
    rw [split, split]
    have ba := cut_estimate (cuts y x)
    conv at ba => rhs; lhs; rw [norm_sub_rev]
    refine signed_root _ _ _ _ _ _ _ _ _ (orth x) (orth y)
      (cut_estimate (cuts x y)) ba (test x y) (cross x y) ?_
    rw [real_inner_comm]
    exact cross y x

variable {J : X →ₗ[ℝ] H} {S : X → X} {P : X → ℝ}

theorem residual_modulus (a : Calculus J S P) (ξ : V → X) (c h : X)
    (hh : ‖J h‖ ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ‖residual (J ∘ S) ξ c - residual (J ∘ S) ξ (c + s^2 • h)‖ ≤
      Fintype.card V * (2*s) := by
  unfold residual
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he : (∑ _ : V, 2*s) = Fintype.card V * (2*s) := by simp
  rw [← he]
  refine sum_le_sum fun i _ => ?_
  have b := a.modulus (ξ i - c) (ξ i - (c + s^2 • h))
  rw [← sub_sub, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)] at b
  simp only [Function.comp_apply, ← sub_sub]
  nlinarith [mul_le_mul_of_nonneg_left ((a.dominates h).trans hh) (sq_nonneg s)]

theorem energy_descent (a : Calculus J S P) (ξ : V → X) (c h : X)
    (hh : ‖J h‖ ≤ 1) (s : ℝ) (hs : 0 < s) :
    energy P ξ (c + s^2 • h) ≤ energy P ξ c -
      3/2 * ⟪residual (J ∘ S) ξ c, J h⟫ * s^2 + 2*Fintype.card V*s^3 := by
  let f := fun t : ℝ => energy P ξ (c + t • h)
  let d := fun t : ℝ => -(3/2) * ⟪residual (J ∘ S) ξ (c + t • h), J h⟫
  have diff (t : ℝ) : HasDerivAt f (d t) t := by
    unfold f d energy residual
    simp only [sum_inner, mul_sum, Function.comp_apply, ← sub_sub]
    exact HasDerivAt.sum fun i _ => a.deriv (ξ i - c) h t
  have bound (u : ℝ) (hu : 0 ≤ u) :
      d (u^2) ≤ -(3/2) * ⟪residual (J ∘ S) ξ c, J h⟫ + 3*Fintype.card V*u := by
    let z := residual (J ∘ S) ξ c - residual (J ∘ S) ξ (c + u^2 • h)
    have b := (real_inner_le_norm z (J h)).trans
      (mul_le_mul (residual_modulus a ξ c h hh u hu) hh (norm_nonneg _) (by positivity))
    unfold z at b
    rw [inner_sub_left] at b
    unfold d
    linarith
  simpa [f] using descent_curve f d _ _ diff bound s hs


theorem normalized_direction (ξ : V → X) (c : X)
    (hz : 0 < ‖residual (J ∘ S) ξ c‖) :
    ∃ h, ‖J h‖ ≤ 1 ∧ ⟪residual (J ∘ S) ξ c, J h⟫ = ‖residual (J ∘ S) ξ c‖ := by
  let z := residual (J ∘ S) ξ c
  have eq : J (∑ i, S (ξ i - c)) = z := by simp [z, residual, map_sum]
  refine ⟨‖z‖⁻¹ • ∑ i, S (ξ i - c), ?_, ?_⟩
  · rw [map_smul, eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hz.ne']
  · change ⟪z, _⟫ = ‖z‖
    rw [map_smul, eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
      pow_two, ← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]

theorem energy_bdd (a : Calculus J S P) (ξ : V → X) :
    BddBelow (Set.range (energy P ξ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact sum_nonneg fun _ _ => a.positive _

theorem cubic_drop (z n : ℝ) (hn : 0 < n) :
    3/2*z*(z/(2*n))^2 - 2*n*(z/(2*n))^3 = z^3/(8*n^2) := by
  field_simp
  ring

theorem residual_gap [Nonempty V] (a : Calculus J S P) (ξ : V → X) (c : X) :
    ‖residual (J ∘ S) ξ c‖^3 / (8*(Fintype.card V : ℝ)^2) ≤
      energy P ξ c - ⨅ x, energy P ξ x := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  rcases (norm_nonneg (residual (J ∘ S) ξ c)).eq_or_lt with hz | hz
  · rw [← hz]
    simpa using sub_nonneg.mpr (ciInf_le (energy_bdd a ξ) c)
  obtain ⟨h, hh, eq⟩ := normalized_direction (J := J) (S := S) ξ c hz
  have b := energy_descent a ξ c h hh (‖residual (J ∘ S) ξ c‖ / (2*Fintype.card V))
    (by positivity)
  rw [eq] at b
  have t := (ciInf_le (energy_bdd a ξ) _).trans b
  rw [← cubic_drop _ _ hn]
  linarith

theorem near_stationary [Nonempty V] (a : Calculus J S P) (ξ : V → X)
    (ε : ℝ) (hε : 0 < ε) : ∃ c, ‖residual (J ∘ S) ξ c‖ < ε := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt (f := energy P ξ)
    (lt_add_of_pos_right _ (show 0 < ε^3 / (8*(Fintype.card V : ℝ)^2) by positivity))
  refine ⟨c, ?_⟩
  by_contra! he
  have b := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.le he 3)
    (show 0 ≤ 8*(Fintype.card V : ℝ)^2 by positivity)).trans (residual_gap a ξ c)
  linarith

/-- Every minimizing sequence has vanishing Hilbert residual. -/
theorem minimizing_residual [Nonempty V] (a : Calculus J S P) (ξ : V → X)
    (c : ℕ → X) (hc : Tendsto (fun j => energy P ξ (c j)) atTop (𝓝 (⨅ x, energy P ξ x))) :
    Tendsto (fun j => residual (J ∘ S) ξ (c j)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have ht : (⨅ x, energy P ξ x) < (⨅ x, energy P ξ x) + ε^3 / (8*(Fintype.card V : ℝ)^2) :=
    lt_add_of_pos_right _ (by positivity)
  filter_upwards [hc.eventually (gt_mem_nhds ht)] with j hj
  rw [dist_zero_right]
  by_contra! h
  have b := (div_le_div_of_nonneg_right (pow_le_pow_left₀ he.le h 3)
    (show 0 ≤ 8*(Fintype.card V : ℝ)^2 by positivity)).trans (residual_gap a ξ (c j))
  change energy P ξ (c j) < _ at hj
  linarith

/-- No minimizer or completeness assumed. -/
theorem finite_poincare [Nonempty V] {l r : E → V} {k : ℝ}
    (g : Gap l r k) (hk : 0 < k) (a : Calculus J S P) (ξ : V → X) :
    radius ξ ≤ 4/k * variation l r ξ := by
  have approx (ε : ℝ) (hε : 0 < ε) :
      radius ξ ≤ 4/k * variation l r ξ + ε^2 / Fintype.card V := by
    obtain ⟨c, hc⟩ := near_stationary a ξ ε hε
    let y := fun i => J (S (ξ i - c))
    have b := gap_hilbert g y
    have edges : (∑ e, ‖y (l e) - y (r e)‖ ^ 2) ≤ 4 * variation l r ξ := by
      unfold variation
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      simpa only [sub_sub_sub_cancel_right] using a.modulus (ξ (l e) - c) (ξ (r e) - c)
    have d := b.trans edges
    simp only [y, a.mass] at d
    have t : ‖∑ i, J (S (ξ i - c))‖ ^ 2 / Fintype.card V ≤ ε^2 / Fintype.card V :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc.le 2) (by positivity)
    refine (radius_le ξ c).trans ?_
    unfold cost
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hk]
    linarith [mul_le_mul_of_nonneg_left t hk.le]
  have lim : Tendsto (fun ε : ℝ => 4/k * variation l r ξ + ε^2 / Fintype.card V)
      (𝓝[>] 0) (𝓝 (4/k * variation l r ξ + (0:ℝ)^2 / Fintype.card V)) :=
    tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).pow 2 |>.div_const _)
  simpa using ge_of_tendsto lim (eventually_mem_nhdsWithin.mono approx)


variable {Y : Type*} [NormedAddCommGroup Y]

omit [NormedSpace ℝ X] in
theorem radius_transport (ξ : V → X) (ζ : V → Y) (T : Y → X)
    (ht : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) :
    radius ξ ≤ (∑ i, ‖ξ i - T (ζ i)‖) + radius ζ := by
  rw [← sub_le_iff_le_add']
  unfold radius
  refine le_ciInf fun c => ?_
  rw [sub_le_iff_le_add', cost, ← sum_add_distrib]
  refine (radius_le ξ (T c)).trans (sum_le_sum fun i _ => ?_)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T (ζ i)) _).trans
    (add_le_add le_rfl (ht _ _))

omit [NormedSpace ℝ X] [Fintype V] in
theorem variation_contract (l r : E → V) (ξ : V → X) (R : X → Y)
    (hr : ∀ x y, ‖R x - R y‖ ≤ ‖x - y‖) :
    variation l r (R ∘ ξ) ≤ variation l r ξ :=
  sum_le_sum fun _ _ => hr _ _

omit [NormedSpace ℝ X] in
theorem corner_limit {l r : E → V} {d : ℝ} (hd : 0 ≤ d) (ξ : V → X)
    {Yj : ℕ → Type*} [∀ j, NormedAddCommGroup (Yj j)]
    (R : ∀ j, X → Yj j) (T : ∀ j, Yj j → X)
    (hr : ∀ j x y, ‖R j x - R j y‖ ≤ ‖x - y‖)
    (ht : ∀ j x y, ‖T j x - T j y‖ ≤ ‖x - y‖)
    (conv : ∀ i, Tendsto (fun j => T j (R j (ξ i))) atTop (𝓝 (ξ i)))
    (localBound : ∀ j, radius (R j ∘ ξ) ≤ d * variation l r (R j ∘ ξ)) :
    radius ξ ≤ d * variation l r ξ := by
  have lim : Tendsto (fun j => ∑ i, ‖ξ i - T j (R j (ξ i))‖) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (univ : Finset V) (fun i _ =>
      ((tendsto_const_nhds (x := ξ i)).sub (conv i)).norm)
  rw [← zero_add (d * _)]
  refine ge_of_tendsto (lim.add_const _) (Eventually.of_forall fun j => ?_)
  exact (radius_transport ξ (R j ∘ ξ) (T j) (ht j)).trans
    (add_le_add le_rfl ((localBound j).trans
      (mul_le_mul_of_nonneg_left (variation_contract l r ξ _ (hr j)) hd)))


omit [NormedSpace ℝ X] in
/-- Transfer from bounded densities to the completion, with arbitrary
pointwise approximants and no linearity requirement on the embedding. -/
theorem dense_transfer {l r : E → V} {d : ℝ} (ι : X → Y) (hi : Isometry ι)
    (dense : DenseRange ι) (p : ∀ x : V → X, radius x ≤ d * variation l r x)
    (ξ : V → Y) : radius ξ ≤ d * variation l r ξ := by
  have approx (i : V) : ∃ x : ℕ → X, Tendsto (fun j => ι (x j)) atTop (𝓝 (ξ i)) := by
    obtain ⟨u, hu, h⟩ := mem_closure_iff_seq_limit.mp (dense (ξ i))
    choose x hx using hu
    exact ⟨x, by simpa only [hx] using h⟩
  choose x hx using approx
  let z := fun j i => x i j
  have iso (u v : X) : ‖ι u - ι v‖ = ‖u - v‖ := by
    simpa [dist_eq_norm] using hi.dist_eq u v
  have err : Tendsto (fun j => ∑ i, ‖ξ i - ι (z j i)‖) atTop (𝓝 0) := by
    simpa [z, Function.comp_def] using tendsto_finset_sum (univ : Finset V) (fun i _ =>
      ((tendsto_const_nhds (x := ξ i)).sub (hx i)).norm)
  have var : Tendsto (fun j => variation l r (z j)) atTop (𝓝 (variation l r ξ)) := by
    simpa only [variation, z, Function.comp_apply, iso] using tendsto_finset_sum
      (univ : Finset E) (fun e _ => ((hx (l e)).sub (hx (r e))).norm)
  rw [← zero_add (d * _)]
  refine ge_of_tendsto (err.add (var.const_mul d)) (Eventually.of_forall fun j => ?_)
  exact (radius_transport ξ (z j) ι (fun u v => (iso u v).le)).trans (add_le_add le_rfl (p _))

theorem load_bound (ξ : V → X →L[ℝ] ℝ) (x : V → X)
    (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1) :
    |∑ i, ξ i (x i)| ≤ radius ξ := by
  refine le_ciInf fun c => ?_
  have eq : ∑ i, (ξ i - c) (x i) = ∑ i, ξ i (x i) := by
    simp only [ContinuousLinearMap.sub_apply, sum_sub_distrib, ← map_sum, zero, map_zero, sub_zero]
  rw [← eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← Real.norm_eq_abs]
  exact ((ξ i - c).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (unit i))

theorem dual_support {l r : E → V} {d : ℝ} (ξ : V → X →L[ℝ] ℝ) (x : V → X)
    (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1)
    (p : radius ξ ≤ d * variation l r ξ) :
    |∑ i, ξ i (x i)| ≤ d * ∑ e, ‖ξ (l e) - ξ (r e)‖ :=
  (load_bound ξ x zero unit).trans p

theorem ball_support (f : X →L[ℝ] ℝ) {d b : ℝ} (hd : 0 ≤ d)
    (hb : ∀ x, ‖x‖ ≤ d → f x ≤ b) : d * ‖f‖ ≤ b := by
  have b0 : 0 ≤ b := by simpa using hb 0 (by simpa using hd)
  rcases hd.eq_or_lt with h | h
  · simpa [← h] using b0
  rw [mul_comm, ← le_div_iff₀ h]
  refine f.opNorm_le_bound (div_nonneg b0 hd) fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  let y := (d / ‖x‖) • x
  have hy : ‖y‖ = d := by
    rw [show y = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h hn),
      div_mul_cancel₀ _ hn.ne']
  have u : |f y| ≤ b := abs_le.mpr ⟨by
    have t := hb (-y) (by rw [norm_neg, hy])
    rw [map_neg] at t
    linarith, hb y hy.le⟩
  unfold y at u
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (div_pos h hn),
    div_mul_eq_mul_div, div_le_iff₀ hn] at u
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ h, mul_comm]
  exact u

theorem edge_support (f : E → X →L[ℝ] ℝ) {d : ℝ} (hd : 0 ≤ d) :
    IsLUB {b : ℝ | ∃ J : E → X, (∀ e, ‖J e‖ ≤ d) ∧ b = ∑ e, f e (J e)}
      (d * ∑ e, ‖f e‖) := by
  constructor
  · rintro _ ⟨J, hj, rfl⟩
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [mul_comm]
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact ((f e).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hj e) (norm_nonneg _)))
  · intro b hb
    rcases isEmpty_or_nonempty E with hem | hne
    ·
      have h : (∑ e, f e 0) ≤ b := hb ⟨fun _ => 0, fun _ => by simpa using hd, rfl⟩
      simpa using h
    refine le_of_forall_pos_le_add fun ε he => ?_
    have hn : 0 < (Fintype.card E : ℝ) := by positivity
    have pick (e : E) : ∃ x, ‖x‖ ≤ d ∧ d * ‖f e‖ - ε / Fintype.card E < f e x := by
      by_contra! h
      exact (not_lt_of_ge (ball_support (f e) hd h))
        (sub_lt_self _ (div_pos he hn))
    choose J hj lower using pick
    have t := sum_le_sum (s := univ) fun e _ => (lower e).le
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne'] at t
    exact sub_le_iff_le_add.mp (t.trans (hb ⟨J, hj, rfl⟩))


omit [NormedSpace ℝ X] in
/-- Pointwise convergence on a dense family suffices for contractions. -/
theorem dense_convergence (T : ℕ → X → X) (ht : ∀ j x y, ‖T j x - T j y‖ ≤ ‖x - y‖)
    (D : Set X) (hd : Dense D) (h : ∀ x ∈ D, Tendsto (fun j => T j x) atTop (𝓝 x))
    (x : X) : Tendsto (fun j => T j x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h y hy) (ε/3) (by positivity)] with j hj
  have b : dist (T j x) (T j y) ≤ dist x y := by simpa [dist_eq_norm] using ht j x y
  rw [dist_comm x y] at hxy
  rw [dist_comm x y] at b
  linarith [dist_triangle (T j x) (T j y) x, dist_triangle (T j y) y x]

omit [NormedSpace ℝ X] in
/-- Varying finite corners: neither the spaces nor their embeddings
need be nested. The calculus is only used on bounded densities. -/
theorem finite_corners [Nonempty V] {l r : E → V} {k : ℝ} (g : Gap l r k) (hk : 0 < k)
    (ξ : V → X) {Yj B Hs : ℕ → Type*}
    [∀ j, NormedAddCommGroup (Yj j)] [∀ j, NormedAddCommGroup (B j)]
    [∀ j, NormedSpace ℝ (B j)] [∀ j, NormedAddCommGroup (Hs j)]
    [∀ j, InnerProductSpace ℝ (Hs j)]
    (R : ∀ j, X → Yj j) (T : ∀ j, Yj j → X)
    (hr : ∀ j x y, ‖R j x - R j y‖ ≤ ‖x - y‖)
    (ht : ∀ j x y, ‖T j x - T j y‖ ≤ ‖x - y‖)
    (conv : ∀ i, Tendsto (fun j => T j (R j (ξ i))) atTop (𝓝 (ξ i)))
    (ι : ∀ j, B j → Yj j) (iso : ∀ j, Isometry (ι j)) (dense : ∀ j, DenseRange (ι j))
    (L : ∀ j, B j →ₗ[ℝ] Hs j) (S : ∀ j, B j → B j) (P : ∀ j, B j → ℝ)
    (a : ∀ j, Calculus (L j) (S j) (P j)) :
    radius ξ ≤ 4/k * variation l r ξ := by
  refine corner_limit (by positivity) ξ R T hr ht conv fun j => ?_
  exact dense_transfer (ι j) (iso j) (dense j) (finite_poincare g hk (a j)) _


omit [NormedSpace ℝ X] in
theorem radius_lipschitz (ξ η : V → X) :
    |radius ξ - radius η| ≤ ∑ i, ‖ξ i - η i‖ := by
  have t (x y : V → X) := radius_transport x y id (fun _ _ => le_rfl)
  have h := t η ξ
  simp only [id_eq, norm_sub_rev (η _)] at h
  have b := t ξ η
  simp only [id_eq] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In the predual formulation a load acts on potentials. The norm-one
bound and zero-sum relation hold in the continuous dual of that space. -/
theorem predual_load (ξ : V → X) (x : V → X →L[ℝ] ℝ)
    (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1) :
    |∑ i, x i (ξ i)| ≤ radius ξ := by
  refine le_ciInf fun c => ?_
  have eq : ∑ i, x i (ξ i - c) = ∑ i, x i (ξ i) := by
    simp only [map_sub, sum_sub_distrib, ← ContinuousLinearMap.sum_apply, zero,
      ContinuousLinearMap.zero_apply, sub_zero]
  rw [← eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← Real.norm_eq_abs]
  exact ((x i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit i))

variable [DecidableEq V]

def divergence (l r : E → V) (J : E → X) (i : V) : X :=
  (∑ e, if l e = i then J e else 0) - ∑ e, if r e = i then J e else 0

omit [NormedSpace ℝ X] in
theorem divergence_zero (l r : E → V) (J : E → X) :
    ∑ i, divergence l r J i = 0 := by
  unfold divergence
  rw [sum_sub_distrib, sum_comm, sum_comm (f := fun i e => if r e = i then J e else 0)]
  simp

theorem divergence_pairing (l r : E → V) (ξ : V → X →L[ℝ] ℝ) (J : E → X) :
    ∑ i, ξ i (divergence l r J i) = ∑ e, (ξ (l e) - ξ (r e)) (J e) := by
  have aux (a : E → V) :
      (∑ i, ξ i (∑ e, if a e = i then J e else 0)) = ∑ e, ξ (a e) (J e) := by
    have eval (i : V) (e : E) :
        ξ i (if a e = i then J e else 0) = if a e = i then ξ i (J e) else 0 := by
      split <;> simp
    simp only [map_sum, eval]
    rw [sum_comm]
    simp
  simp only [divergence, map_sub, sum_sub_distrib, aux, ContinuousLinearMap.sub_apply]

theorem divergence_support (l r : E → V) (ξ : V → X →L[ℝ] ℝ) {d : ℝ} (hd : 0 ≤ d) :
    IsLUB {b : ℝ | ∃ J : E → X, (∀ e, ‖J e‖ ≤ d) ∧
        b = ∑ i, ξ i (divergence l r J i)} (d * variation l r ξ) := by
  simp only [divergence_pairing]
  exact edge_support (fun e => ξ (l e) - ξ (r e)) hd

/-- Support inequality in order form; no assertion of norm attainment. -/
theorem support_comparison {l r : E → V} {d : ℝ} (hd : 0 ≤ d)
    (ξ : V → X →L[ℝ] ℝ) (x : V → X) (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1)
    (p : radius ξ ≤ d * variation l r ξ) (b : ℝ)
    (upper : ∀ J : E → X, (∀ e, ‖J e‖ ≤ d) → ∑ i, ξ i (divergence l r J i) ≤ b) :
    |∑ i, ξ i (x i)| ≤ b := by
  refine (dual_support ξ x zero unit p).trans ((divergence_support l r ξ hd).2 ?_)
  rintro _ ⟨J, hj, rfl⟩
  exact upper J hj

end EMG.Potentials
