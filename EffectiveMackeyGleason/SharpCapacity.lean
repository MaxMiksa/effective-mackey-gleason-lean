import EffectiveMackeyGleason.Capacity
import EffectiveMackeyGleason.SignedRoot

noncomputable section
namespace EMG.SharpCapacity

open Potentials SignedRoot

def gap : ℝ := 24 * (1 - Real.sqrt 23 / 12)

def capacity : ℝ := coefficient / gap

def kappa : ℝ := 1 + 16 / (Real.sqrt 3 * (1 - Real.sqrt 23 / 12))

theorem gap_pos : 0 < gap := by
  have h : Real.sqrt 23 < 12 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold gap
  linarith

theorem capacity_pos : 0 < capacity := div_pos coefficient_pos gap_pos

theorem kappa_eq : kappa = 1 + 96 * capacity := by
  unfold kappa capacity coefficient gap
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem kappa_bounds : 16.38709 < kappa ∧ kappa < 16.38710 := by
  have a : (1.73205080 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have b : Real.sqrt 3 < 1.73205081 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have c : (4.79583152 : ℝ) < Real.sqrt 23 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have d : Real.sqrt 23 < 4.79583153 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have p : 0 < 1 - Real.sqrt 23 / 12 := by linarith
  have q := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) p
  unfold kappa
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ q]
    linarith [mul_lt_mul_of_pos_right b p]
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ q]
    linarith [mul_lt_mul_of_pos_right a p]

section FiniteTrace

variable {B H V E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype V] [Fintype E] [Nonempty V] {l r : E → V} {k : ℝ}
  {J : B →ₗ[ℝ] H} {S : B → B} {P : B → ℝ}

/-- Bounded density calculus before applying the signed root estimate. -/
structure TraceData (J : B →ₗ[ℝ] H) (S : B → B) (P : B → ℝ) : Prop where
  dominates : ∀ x, ‖x‖ ≤ ‖J x‖
  mass : ∀ x, ‖J (S x)‖ ^ 2 = ‖x‖
  positive : ∀ x, 0 ≤ P x
  deriv : ∀ x h t, HasDerivAt (fun u : ℝ => P (x - u • h))
    (-(3 / 2) * inner (𝕜 := ℝ) (J (S (x - t • h))) (J h)) t
  model : Nonempty (Model J S)

theorem TraceData.modulus (a : TraceData J S P) (x y : B) :
    ‖J (S x) - J (S y)‖ ^ 2 ≤ coefficient * ‖x - y‖ := by
  obtain ⟨m⟩ := a.model
  exact m.modulus x y

theorem TraceData.calculus (a : TraceData J S P) : Calculus J S P :=
  ⟨a.dominates, a.mass, fun x y => (a.modulus x y).trans
    (mul_le_mul_of_nonneg_right coefficient_le (norm_nonneg _)), a.positive, a.deriv⟩

theorem finite_poincare (g : Gap l r k) (hk : 0 < k)
    (a : TraceData J S P) (ξ : V → B) :
    radius ξ ≤ coefficient / k * variation l r ξ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c, hc⟩ := near_stationary a.calculus ξ (Real.sqrt ε) (by positivity)
  have small : ‖Potentials.residual (J ∘ S) ξ c‖ ^ 2 / (Fintype.card V : ℝ) ≤ ε := by
    have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card V)).2
    have h := pow_le_pow_left₀ (norm_nonneg _) hc.le 2
    rw [Real.sq_sqrt hε.le] at h
    exact h.trans (le_mul_of_one_le_right hε.le hn)
  have bound : k * (cost ξ c -
      ‖Potentials.residual (J ∘ S) ξ c‖ ^ 2 / (Fintype.card V : ℝ)) ≤
      coefficient * variation l r ξ := by
    have h := gap_hilbert g (fun i => J (S (ξ i - c)))
    simp only [a.mass] at h
    refine h.trans ?_
    unfold variation
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    simpa only [sub_sub_sub_cancel_right] using a.modulus (ξ (l e) - c) (ξ (r e) - c)
  rw [mul_comm k, ← le_div_iff₀ hk, ← div_mul_eq_mul_div] at bound
  linarith [radius_le ξ c]

end FiniteTrace

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {n m : ℕ}

/-- Finite-family transport through dense bounded densities. -/
structure Approximation (ξ : Fin n → X) where
  Y : ℕ → Type u
  B : ℕ → Type u
  H : ℕ → Type u
  [groupY : ∀ j, NormedAddCommGroup (Y j)]
  [groupB : ∀ j, NormedAddCommGroup (B j)]
  [spaceB : ∀ j, NormedSpace ℝ (B j)]
  [groupH : ∀ j, NormedAddCommGroup (H j)]
  [spaceH : ∀ j, InnerProductSpace ℝ (H j)]
  restrict : ∀ j, X → Y j
  extend : ∀ j, Y j → X
  down : ∀ j x y, ‖restrict j x - restrict j y‖ ≤ ‖x - y‖
  up : ∀ j x y, ‖extend j x - extend j y‖ ≤ ‖x - y‖
  conv : ∀ i, Filter.Tendsto (fun j => extend j (restrict j (ξ i))) Filter.atTop (nhds (ξ i))
  embed : ∀ j, B j → Y j
  iso : ∀ j, Isometry (embed j)
  dense : ∀ j, DenseRange (embed j)
  J : ∀ j, B j →ₗ[ℝ] H j
  S : ∀ j, B j → B j
  P : ∀ j, B j → ℝ
  traceData : ∀ j, TraceData (J j) (S j) (P j)

def PredualTransport (X : Type u) [NormedAddCommGroup X] : Prop :=
  ∀ {n : ℕ} (ξ : Fin n → X), Nonempty (Approximation ξ)

def Transport (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  PredualTransport (X →L[ℝ] ℝ)

omit [NormedSpace ℝ X] in
theorem predual_poincare [Nonempty (Fin n)] {l r : Fin m → Fin n}
    (g : Gap l r gap) (t : PredualTransport X) (ξ : Fin n → X) :
    radius ξ ≤ capacity * variation l r ξ := by
  obtain ⟨a⟩ := t ξ
  letI := a.groupY
  letI := a.groupB
  letI := a.spaceB
  letI := a.groupH
  letI := a.spaceH
  refine corner_limit capacity_pos.le ξ a.restrict a.extend a.down a.up a.conv ?_
  intro j
  exact dense_transfer (a.embed j) (a.iso j) (a.dense j)
    (finite_poincare g gap_pos (a.traceData j)) _

theorem poincare [Nonempty (Fin n)] {l r : Fin m → Fin n}
    (g : Gap l r gap) (t : Transport X) (ξ : Fin n → X →L[ℝ] ℝ) :
    radius ξ ≤ capacity * variation l r ξ :=
  predual_poincare g t ξ

theorem exact_flow [Nonempty (Fin n)] {l r : Fin m → Fin n}
    (g : Gap l r gap) (t : PredualTransport X)
    (x : Fin n → X →L[ℝ] ℝ) (hz : ∑ v, x v = 0) (hu : ∀ v, ‖x v‖ ≤ 1) :
    ∃ j, (∀ e, ‖j e‖ ≤ capacity) ∧ divergence l r j = x :=
  Separation.exact_of_predual_support capacity_pos.le x
    (fun ξ => (predual_load ξ x hz hu).trans (predual_poincare g t ξ))

theorem flow_eta [Nonempty (Fin n)] {l r : Fin m → Fin n}
    (g : Gap l r gap) (t : Transport X)
    (x : Fin n → X) (hz : ∑ v, x v = 0) (hu : ∀ v, ‖x v‖ ≤ 1) (η : ℝ) (hη : 0 < η) :
    ∃ j, (∀ e, ‖j e‖ ≤ capacity + η) ∧ divergence l r j = x :=
  Separation.flow_eta g gap_pos capacity_pos.le x hz hu (poincare g t) η hη

abbrev Dart (n : ℕ) := Fin n × Fin 24

def tail (s : Dart n ≃ Fin m × Bool) (e : Fin m) : Fin n := (s.symm (e, true)).1

def head (s : Dart n ≃ Fin m × Bool) (e : Fin m) : Fin n := (s.symm (e, false)).1

def Expanders : Prop :=
  ∀ N : ℕ, ∃ n m : ℕ, N < n ∧ ∃ s : Dart n ≃ Fin m × Bool, Gap (tail s) (head s) gap

section Darts

variable {A : Type*} [NormedAddCommGroup A]

def signed (j : Fin m → A) (p : Fin m × Bool) : A :=
  if p.2 then j p.1 else -j p.1

theorem incidence (s : Dart n ≃ Fin m × Bool) (j : Fin m → A) (v : Fin n) :
    ∑ i, signed j (s (v, i)) = divergence (tail s) (head s) j v := by
  let f := fun p : Dart n => if p.1 = v then signed j (s p) else 0
  calc
    _ = ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp [f]
    _ = ∑ p, f (s.symm p) := (s.symm.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [f, Fintype.sum_bool, signed, divergence, tail, head, sub_eq_add_neg,
        Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp

theorem cancellation (s : Dart n ≃ Fin m × Bool) (j : Fin m → A)
    {F : A → ℝ} (odd : ∀ x, F (-x) = -F x) :
    ∑ v, ∑ i, F (signed j (s (v, i))) = 0 := by
  have h := s.sum_comp (fun p => F (signed j p))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa [Fintype.sum_bool, signed, odd] using h

end Darts

variable {F : X → ℝ} {q : ℝ}

omit [NormedSpace ℝ X] in
theorem block_cost (a : Quasi F q) (hq : 0 ≤ q) (k : ℕ) (x : Fin (Flow.width k) → X)
    {d : ℝ} (b : ∀ i, ‖x i‖ ≤ d) :
    ‖∑ i, x i‖ ≤ Flow.width k * d ∧
    |F (∑ i, x i) - ∑ i, F (x i)| ≤ k * q * (Flow.width k * d) := by
  have h := row_cost a hq (Flow.pack k x)
  rw [Flow.pack_root, Flow.pack_leaves, Flow.pack_leaves] at h
  have hsum : ∑ i, ‖x i‖ ≤ Flow.width k * d := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)
  exact ⟨h.1.trans hsum, h.2.trans (mul_le_mul_of_nonneg_left hsum (by positivity))⟩

/-- Charge the root at the load and the smaller branch, not both branches. -/
theorem reverse_root (h : Homog F) (a : Quasi F q) (x y : X) :
    |F (x + y) - F x - F y| ≤ q * (‖x + y‖ + ‖x‖) := by
  have b := a (x + y) (-x)
  rw [defect, add_right_comm, add_neg_cancel, zero_add, homog_neg h, norm_neg] at b
  rw [← abs_neg, show -(F (x + y) - F x - F y) = F y - F (x + y) - -F x by ring]
  exact b

theorem vertex_cost (h : Homog F) (a : Quasi F q) (hq : 0 ≤ q)
    (x : Fin 24 → X) {d : ℝ} (b : ∀ i, ‖x i‖ ≤ d) (u : ‖∑ i, x i‖ ≤ 1) :
    |F (∑ i, x i) - ∑ i, F (x i)| ≤ (1 + 96 * d) * q := by
  let y : Fin 8 → X := fun i => x (Fin.castAdd 16 i)
  let z : Fin 16 → X := fun i => x (Fin.natAdd 8 i)
  have hy := block_cost a hq 3 y (fun i => b (Fin.castAdd 16 i))
  have hz := block_cost a hq 4 z (fun i => b (Fin.natAdd 8 i))
  change ‖∑ i, y i‖ ≤ (8 : ℕ) * d ∧
    |F (∑ i, y i) - ∑ i, F (y i)| ≤ (3 : ℕ) * q * ((8 : ℕ) * d) at hy
  change ‖∑ i, z i‖ ≤ (16 : ℕ) * d ∧
    |F (∑ i, z i) - ∑ i, F (z i)| ≤ (4 : ℕ) * q * ((16 : ℕ) * d) at hz
  norm_num at hy hz
  have ux : (∑ i, x i) = (∑ i, y i) + ∑ i, z i := Fin.sum_univ_add (a := 8) (b := 16) x
  have fx : (∑ i, F (x i)) = (∑ i, F (y i)) + ∑ i, F (z i) :=
    Fin.sum_univ_add (a := 8) (b := 16) (fun i => F (x i))
  rw [ux] at u
  rw [ux, fx]
  have hr := (reverse_root h a (∑ i, y i) (∑ i, z i)).trans
    (mul_le_mul_of_nonneg_left (add_le_add u hy.1) hq)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hr, abs_le.mp hy.2, abs_le.mp hz.2]

theorem flow_bound (s : Dart n ≃ Fin m × Bool) (j : Fin m → X)
    (h : Homog F) (a : Quasi F q) (hq : 0 ≤ q) {d : ℝ} (b : ∀ e, ‖j e‖ ≤ d)
    (x : Fin n → X) (hx : ∀ v, ‖x v‖ ≤ 1) (div : divergence (tail s) (head s) j = x) :
    |∑ v, F (x v)| ≤ n * ((1 + 96 * d) * q) := by
  have hv (v : Fin n) :
      |F (x v) - ∑ i, F (signed j (s (v, i)))| ≤ (1 + 96 * d) * q := by
    have hi := incidence s j v
    rw [div] at hi
    rw [← hi]
    refine vertex_cost h a hq _ ?_ (by rw [hi]; exact hx v)
    intro i
    unfold signed
    split
    · exact b _
    · rw [norm_neg]
      exact b _
  have hb := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun v _ => hv v))
  simpa only [Finset.sum_sub_distrib, cancellation s j (homog_neg h), sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hb

theorem unit_bound [Nonempty (Fin n)] {s : Dart n ≃ Fin m × Bool}
    (g : Gap (tail s) (head s) gap) (t : Transport X)
    (h : Homog F) (a : Quasi F q) (hq : 0 ≤ q)
    (x : Fin n → X) (zero : ∑ i, x i = 0) (unit : ∀ i, ‖x i‖ ≤ 1) :
    |∑ v, F (x v)| ≤ n * (kappa * q) := by
  rw [kappa_eq]
  let f := fun η : ℝ => (n : ℝ) * ((1 + 96 * (capacity + η)) * q)
  have cf : Continuous f := by unfold f; fun_prop
  have hb : |∑ v, F (x v)| ≤ f 0 := by
    apply ge_of_tendsto (cf.continuousWithinAt (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨j, b, div⟩ := flow_eta g t x zero unit η hη
    exact flow_bound s j h a hq b x unit div
  simpa [f] using hb

theorem scaled_bound [Nonempty (Fin n)] {s : Dart n ≃ Fin m × Bool}
    (g : Gap (tail s) (head s) gap) (t : Transport X)
    (h : Homog F) (a : Quasi F q) (hq : 0 ≤ q)
    (x : Fin n → X) (zero : ∑ i, x i = 0) {w : ℝ} (hw : 0 < w)
    (hx : ∀ i, ‖x i‖ ≤ w) :
    |∑ v, F (x v)| ≤ w * (n * (kappa * q)) := by
  have hz : ∑ i, w⁻¹ • x i = 0 := by rw [← Finset.smul_sum, zero, smul_zero]
  have hu (i : Fin n) : ‖w⁻¹ • x i‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), inv_mul_le_iff₀ hw, mul_one]
    exact hx i
  have hb := unit_bound g t h a hq (fun i => w⁻¹ • x i) hz hu
  simp only [h w⁻¹, ← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hw)] at hb
  exact (inv_mul_le_iff₀ hw).mp hb

theorem balance (g : Expanders) (t : Transport X)
    (h : Homog F) (a : Quasi F q) (hq : 0 ≤ q) : EMG.Balanced F (kappa * q) := by
  intro l hz
  by_cases hm : 0 < mass l
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N, hN⟩ := Flow.ratio_threshold l.length (kappa * q * mass l) hε
    obtain ⟨n, m, hn, s, hg⟩ := g N
    obtain ⟨hl, hr⟩ := hN n hn
    haveI : Nonempty (Fin n) := ⟨⟨N, hn⟩⟩
    obtain ⟨x, hzero, hx, hf⟩ := Flow.loads l hz hm hl
    have hd : 0 < (n : ℝ) - l.length := sub_pos.mpr (by exact_mod_cast hl)
    rw [← hf F h, List.map_ofFn, List.sum_ofFn]
    refine (scaled_bound hg t h a hq x hzero (div_pos hm hd) hx).trans ?_
    convert hr using 1
    ring
  · obtain ⟨he, hf⟩ := Flow.mass_nonpos l (not_lt.mp hm)
    rw [he, hf F h, abs_zero, mul_zero]

theorem unrestricted (g : Expanders) (t : Transport X)
    (h : Homog F) (a : Quasi F q) (hq : 0 ≤ q) :
    ∃ f : X →ₗ[ℝ] ℝ, Growth (fun x => F x - f x) (kappa * q) :=
  linearize h (balance g t h a hq)

theorem linearization (g : Expanders) (t : Transport X) : Kzero X kappa := by
  refine ⟨by linarith [kappa_bounds.1], ?_⟩
  intro F B q h b hq a
  exact continuous_fit h (balance g t h a hq) b

theorem linearization_decimal (g : Expanders) (t : Transport X) : Kzero X 16.38710 := by
  refine ⟨by norm_num, ?_⟩
  intro F B q h b hq a
  obtain ⟨f, hf⟩ := (linearization g t).2 h b hq a
  exact ⟨f, fun x => (hf x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right kappa_bounds.2.le hq) (norm_nonneg x))⟩

/-- Transfer to any contractive linear retract, including a real form
or a rectangular corner. The input growth constant need not be positive. -/
theorem retract {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : ℝ} (h : Kzero X K) (i : Y →L[ℝ] X) (p : X →L[ℝ] Y)
    (hi : ∀ y, ‖i y‖ ≤ ‖y‖) (hp : ∀ x, ‖p x‖ ≤ ‖x‖) (inv : ∀ y, p (i y) = y) :
    Kzero Y K := by
  refine ⟨h.1, ?_⟩
  intro F B q hh hb hq ha
  have hh' : Homog (F ∘ p) := by
    intro t x
    simp only [Function.comp_apply, map_smul, hh t]
  have hb' : Growth (F ∘ p) |B| := by
    intro x
    exact (hb (p x)).trans (mul_le_mul (le_abs_self _) (hp x) (norm_nonneg _) (abs_nonneg _))
  have ha' : Quasi (F ∘ p) q := by
    intro x y
    simp only [defect, Function.comp_apply, map_add]
    exact (ha (p x) (p y)).trans (mul_le_mul_of_nonneg_left (add_le_add (hp x) (hp y)) hq)
  obtain ⟨f, hf⟩ := h.2 hh' hb' hq ha'
  refine ⟨f.comp i, fun y => ?_⟩
  simpa only [Function.comp_apply, inv, ContinuousLinearMap.comp_apply] using
    (hf (i y)).trans (mul_le_mul_of_nonneg_left (hi y) (mul_nonneg h.1 hq))

end EMG.SharpCapacity
