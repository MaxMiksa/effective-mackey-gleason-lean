import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

open Filter Topology
namespace EMG.Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Select a free filter realizing a finite liminf, not a weak-star subsequence. -/
theorem liminf_ultrafilter (c : ℕ → ℝ)
    (hlo : IsBoundedUnder (· ≥ ·) atTop c)
    (hhi : IsCoboundedUnder (· ≥ ·) atTop c) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      Tendsto c U (𝓝 (liminf c atTop)) := by
  let b := liminf c atTop
  have hc : MapClusterPt b atTop c := by
    apply mapClusterPt_iff_frequently.mpr
    intro s hs
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
    have hf := frequently_lt_of_liminf_lt hhi (show liminf c atTop < b + r from
      lt_add_of_pos_right _ hr)
    have he := eventually_lt_of_lt_liminf (show b - r < liminf c atTop from
      sub_lt_self _ hr) hlo
    exact (hf.and_eventually he).mono fun i hi => hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hi.1, hi.2])
  let F := comap c (𝓝 b) ⊓ atTop
  haveI : F.NeBot := by
    apply (map_neBot_iff c).mp
    rw [show F = _ from rfl, Filter.push_pull']
    exact hc
  have hu := Ultrafilter.of_le F
  exact ⟨Ultrafilter.of F, hu.trans inf_le_right, tendsto_comap.mono_left
    (hu.trans inf_le_left)⟩

/-- Pointwise ultralimits preserve linearity and the limiting operator norm bound. -/
theorem dual_limit (U : Ultrafilter ℕ) (g : ℕ → E →L[ℝ] ℝ)
    {M : ℕ → ℝ} {b : ℝ} (hm : Tendsto M U (𝓝 b))
    (hg : ∀ᶠ n in (U : Filter ℕ), ‖g n‖ ≤ M n) :
    ∃ φ : E →L[ℝ] ℝ, ‖φ‖ ≤ b ∧ ∀ x, Tendsto (fun n => g n x) U (𝓝 (φ x)) := by
  have hb : 0 ≤ b := ge_of_tendsto hm (hg.mono fun n hn => (norm_nonneg _).trans hn)
  have hx (x : E) : ∃ a : ℝ, Tendsto (fun n => g n x) U (𝓝 a) := by
    let R := (b + 1) * ‖x‖
    have he : ∀ᶠ n in (U : Filter ℕ), g n x ∈ Set.Icc (-R) R := by
      filter_upwards [hg, hm.eventually (gt_mem_nhds (lt_add_one b))] with n hn hn'
      apply abs_le.mp
      rw [← Real.norm_eq_abs]
      exact ((g n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hn.trans hn'.le) (norm_nonneg x))
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (U.map (fun n => g n x)) (show Set.Icc (-R) R ∈ _ from he)
    exact ⟨a, ha⟩
  choose v hv using hx
  let l : E →ₗ[ℝ] ℝ :=
    { toFun := v
      map_add' := fun x y => tendsto_nhds_unique (hv (x + y))
        (by simpa only [map_add] using (hv x).add (hv y))
      map_smul' := fun r x => tendsto_nhds_unique (hv (r • x))
        (by simpa only [map_smul, RingHom.id_apply, smul_eq_mul] using (hv x).const_mul r) }
  have hl (x : E) : ‖l x‖ ≤ b * ‖x‖ := by
    apply le_of_tendsto_of_tendsto (hv x).norm (hm.mul_const ‖x‖)
    exact hg.mono fun n hn => ((g n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg x))
  exact ⟨l.mkContinuous b hl, ContinuousLinearMap.opNorm_le_bound _ hb hl, hv⟩

/-- The additive slack is paid once; neither the Lipschitz coefficient nor
the norm of the limiting functional contributes to the final error. -/
theorem closure_error (P : Set E) (f : E → ℝ) (φ : E →L[ℝ] ℝ)
    {L δ r : ℝ} {p : E} (hp : p ∈ closure P)
    (hN : ∀ q ∈ P, |f p - f q| ≤ L * ‖q - p‖ + δ)
    (hfit : ∀ q ∈ P, |f q - φ q| ≤ r) :
    |f p - φ p| ≤ r + δ := by
  obtain ⟨q, hq, ht⟩ := mem_closure_iff_seq_limit.mp hp
  have hzero := tendsto_iff_norm_sub_tendsto_zero.mp ht
  have hright := ((hzero.const_mul L).add_const δ).add_const r
  have hleft := ((φ.continuous.continuousAt.tendsto.comp ht).const_sub (f p)).abs
  rw [mul_zero, zero_add, add_comm δ r] at hright
  exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun n =>
    (abs_sub_le _ (f (q n)) _).trans (add_le_add (hN _ (hq n)) (hfit _ (hq n))))


/-- Finite spectral input on a real self-adjoint stage. Every subsum is
a projection; no dual estimate is included in the input. -/
def SpectralStage (S : Submodule ℝ E) (P : Set E) : Prop :=
  ∀ x : S, ∃ (s : Finset ℕ) (a : ℕ → ℝ) (e : ℕ → S),
    x = ∑ i ∈ s, a i • e i ∧ (∀ i ∈ s, |a i| ≤ ‖x‖) ∧
    ∀ t ⊆ s, ((∑ i ∈ t, e i : S) : E) ∈ P

theorem stage_norm {S : Submodule ℝ E} {P : Set E} (hs : SpectralStage S P)
    (g : S →L[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ x : S, (x : E) ∈ P → |g x| ≤ B) : ‖g‖ ≤ 2 * B := by
  apply g.opNorm_le_bound (by positivity)
  intro x
  obtain ⟨s, a, e, he, ha, hp⟩ := hs x
  let pos := fun i => 0 ≤ g (e i)
  have hsub (t : Finset ℕ) (ht : t ⊆ s) : |∑ i ∈ t, g (e i)| ≤ B := by
    rw [← map_sum]
    exact hg _ (hp t ht)
  have hmass : ∑ i ∈ s, |g (e i)| ≤ 2 * B := by
    rw [← Finset.sum_filter_add_sum_filter_not s pos]
    have h₁ := (abs_le.mp (hsub _ (Finset.filter_subset pos s))).2
    have h₂ := (abs_le.mp (hsub _ (Finset.filter_subset (fun i => ¬ pos i) s))).1
    rw [Finset.sum_congr (rfl : s.filter pos = _) (fun i hi =>
      abs_of_nonneg (show 0 ≤ g (e i) from (Finset.mem_filter.mp hi).2)),
      Finset.sum_congr (rfl : s.filter (fun i => ¬ pos i) = _) (fun i hi =>
        abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ g (e i) from (Finset.mem_filter.mp hi).2))),
      Finset.sum_neg_distrib]
    linarith
  rw [Real.norm_eq_abs, congrArg g he, map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s, |g (e i)| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (ha i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hmass (norm_nonneg _)

/-- §V.1. Index the cofinal stages themselves by n. The union estimate
and the norm-closure estimate have different constants. -/
theorem uhf_norm_closure (S : ℕ → Submodule ℝ E) (P : ℕ → Set E)
    (hP : Monotone P) (hS : ∀ n, P n ⊆ (S n : Set E))
    (hspec : ∀ n, SpectralStage (S n) (P n))
    (f : E → ℝ) (A : Set E) (hdense : A ⊆ closure (⋃ n, P n))
    {B L D ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ p ∈ ⋃ n, P n, |f p| ≤ B)
    (hN : ∀ p ∈ A, ∀ q ∈ ⋃ n, P n, |f p - f q| ≤ L * ‖p - q‖ + 2 * D * ε)
    (C : ℕ → ℝ) (hc : ∀ n, 0 ≤ C n)
    (hfinite : IsCoboundedUnder (· ≥ ·) atTop C)
    (hfit : ∀ n, ∃ g : S n →L[ℝ] ℝ, ∀ x : S n, (x : E) ∈ P n →
        |f x - g x| ≤ C n * ε) :
    ∃ φ : E →L[ℝ] ℝ, ‖φ‖ ≤ 2 * (B + liminf C atTop * ε) ∧
      (∀ p ∈ ⋃ n, P n, |f p - φ p| ≤ liminf C atTop * ε) ∧
      ∀ p ∈ A, |f p - φ p| ≤ (liminf C atTop + 2 * D) * ε := by
  obtain ⟨U, hu, hlim⟩ := liminf_ultrafilter C ⟨0, eventually_map.mpr (Eventually.of_forall hc)⟩ hfinite
  choose g hg using hfit
  choose G hG hnorm using fun n => Real.exists_extension_norm_eq (S n) (g n)
  have hbound (n : ℕ) : ‖G n‖ ≤ 2 * (B + C n * ε) := by
    rw [hnorm]
    apply stage_norm (hspec n) _ (add_nonneg hB (mul_nonneg (hc n) hε))
    intro x hx
    have h₁ := abs_le.mp (hg n x hx)
    have h₂ := abs_le.mp (hf x (Set.mem_iUnion.mpr ⟨n, hx⟩))
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨φ, hφ, ht⟩ := dual_limit U G (((hlim.mul_const ε).const_add B).const_mul 2)
    (Eventually.of_forall hbound)
  have hUnion (p : E) (hp : p ∈ ⋃ n, P n) : |f p - φ p| ≤ liminf C atTop * ε := by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hp
    apply le_of_tendsto_of_tendsto ((ht p).const_sub (f p)).abs (hlim.mul_const ε)
    filter_upwards [(eventually_ge_atTop m).filter_mono hu] with n hn
    have hx := hP hn hm
    let x : S n := ⟨p, hS n hx⟩
    change |f p - G n (x : E)| ≤ C n * ε
    rw [hG n x]
    exact hg n x hx
  refine ⟨φ, hφ, hUnion, fun p hp => ?_⟩
  rw [add_mul]
  apply closure_error _ f φ (hdense hp) _ hUnion (L := L)
  intro q hq
  rw [norm_sub_rev]
  exact hN p hp q hq


/-- A dyadic normalized rank. -/
def DyadicTrace (r : ℝ) : Prop := ∃ k m : ℕ, r = (m : ℝ) / 2 ^ k

theorem one_third_not_dyadic : ¬ DyadicTrace (1 / 3) := by
  rintro ⟨k, m, h⟩
  have he : (2 : ℝ) ^ k = 3 * (m : ℝ) := by
    have h' := (div_eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)
      (by positivity : (2 : ℝ) ^ k ≠ 0)).mp h
    linarith
  have he' : (2 : ℕ) ^ k = 3 * m := by exact_mod_cast he
  exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ⟨m, he'⟩)

variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R] [NormOneClass R]

def Projection (p : R) : Prop := IsSelfAdjoint p ∧ p * p = p

theorem reflection_norm {p : R} (hp : Projection p) : ‖p + p - 1‖ = 1 := by
  have h := CStarRing.norm_star_mul_self (x := p + p - 1)
  rw [star_sub, star_add, hp.1.star_eq, star_one, sub_mul, one_mul,
    add_mul, mul_sub, mul_add, hp.2, mul_one] at h
  rw [show p + p - p + (p + p - p) - (p + p - 1) = 1 by abel, norm_one] at h
  nlinarith [norm_nonneg (p + p - 1)]

/-- A Neumann-series intertwiner avoids polar decomposition. -/
theorem close_trace_eq [CompleteSpace R] (τ : R → ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {p q : R} (hp : Projection p) (hq : Projection q) (hd : ‖p - q‖ < 1) :
    τ p = τ q := by
  have hsmall : ‖(p - q) * (p + p - 1)‖ < 1 :=
    (norm_mul_le _ _).trans_lt (by rw [reflection_norm hp, mul_one]; exact hd)
  let u := Units.oneSub _ hsmall
  have hu : (u : R) = q * p + (1 - q) * (1 - p) := by
    dsimp [u]
    rw [sub_mul, mul_sub, mul_add, hp.2, mul_one]
    noncomm_ring
  have hi : (u : R) * p = q * u := by
    rw [hu, add_mul, mul_add, mul_assoc, hp.2, mul_assoc, sub_mul (1 : R) p p, one_mul,
      hp.2, sub_self, mul_zero, add_zero, ← mul_assoc, hq.2, ← mul_assoc,
      mul_sub q 1 q, mul_one, hq.2, sub_self, zero_mul, add_zero]
  calc
    τ p = τ ((↑u⁻¹ : R) * (↑u * p)) := by rw [← mul_assoc, u.inv_mul, one_mul]
    _ = τ ((↑u * p) * (↑u⁻¹ : R)) := hτ _ _
    _ = τ q := by rw [hi, mul_assoc, u.mul_inv, mul_one]

variable [NormedSpace ℝ R]

theorem projection_distance_le {p q : R} (hp : Projection p) (hq : Projection q) :
    ‖p - q‖ ≤ 1 := by
  have h := norm_sub_le (p + p - 1) (q + q - 1)
  rw [reflection_norm hp, reflection_norm hq,
    show p + p - 1 - (q + q - 1) = (2 : ℝ) • (p - q) by rw [two_smul]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

omit [NormedSpace ℝ R] in
theorem dyadic_of_closure [CompleteSpace R] (τ : R → ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (P : Set R)
    (hP : ∀ q ∈ P, Projection q ∧ DyadicTrace (τ q))
    {p : R} (hp : Projection p) (hd : p ∈ closure P) : DyadicTrace (τ p) := by
  obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.mp hd 1 one_pos
  rw [dist_eq_norm] at hdist
  rw [close_trace_eq τ hτ hp (hP q hq).1 hdist]
  exact (hP q hq).2

theorem non_dyadic_obstruction [CompleteSpace R] (τ : R → ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {p q : R} (hp : Projection p) (hq : Projection q)
    (hn : ¬ DyadicTrace (τ p)) (hd : DyadicTrace (τ q)) : ‖p - q‖ = 1 := by
  refine le_antisymm (projection_distance_le hp hq) (le_of_not_gt fun h => hn ?_)
  rwa [close_trace_eq τ hτ hp hq h]


omit [NormedSpace ℝ R] in
theorem reflection_isometry {p : R} (hp : Projection p) (x : R) :
    ‖(p + p - 1) * x‖ = ‖x‖ := by
  have h (y : R) : ‖(p + p - 1) * y‖ ≤ ‖y‖ :=
    (norm_mul_le _ _).trans (by rw [reflection_norm hp, one_mul])
  have he : (p + p - 1) * (p + p - 1) = 1 := by
    rw [sub_mul, one_mul, add_mul, mul_sub, mul_add, hp.2, mul_one]
    abel
  refine le_antisymm (h x) ?_
  simpa only [← mul_assoc, he, one_mul] using h ((p + p - 1) * x)

/-- The reflection trick gives the sharp scalar cut estimate without
invoking a perturbation theorem for spectra. -/
theorem eigenvalue_cut {p a e : R} {r : ℝ} (hp : Projection p)
    (he : ‖e‖ = 1) (ha : a * e = r • e) :
    |r - (if 1 / 2 ≤ r then 1 else 0)| ≤ ‖a - p‖ := by
  have h := abs_norm_sub_norm_le ((a + a - 1) * e) ((p + p - 1) * e)
  have h₁ : (a + a - 1) * e = (r + r - 1) • e := by
    rw [sub_mul, add_mul, ha, one_mul, sub_smul, add_smul, one_smul]
  have h₂ := h.trans (by
    rw [← sub_mul]
    exact norm_mul_le _ _ : ‖(a + a - 1) * e - (p + p - 1) * e‖ ≤
      ‖(a + a - 1) - (p + p - 1)‖ * ‖e‖)
  rw [reflection_isometry hp, h₁, he, norm_smul, he, mul_one, mul_one,
    Real.norm_eq_abs, show a + a - 1 - (p + p - 1) = (2 : ℝ) • (a - p) by
      rw [two_smul]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    at h₂
  split
  · rw [abs_of_nonneg (by linarith : 0 ≤ r + r - 1), abs_le] at h₂
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_neg (by linarith : r + r - 1 < 0), abs_le] at h₂
    rw [abs_le]
    constructor <;> linarith

/-- Data supplied by finite-dimensional diagonalization: spectral projections,
subsum closure and the upper half of the diagonal norm identity. -/
def FiniteDiagonal (a : R) (P : Set R) : Prop :=
  ∃ (s : Finset ℕ) (e : ℕ → R) (r : ℕ → ℝ),
    a = ∑ i ∈ s, r i • e i ∧
    (∀ i ∈ s, ‖e i‖ = 1 ∧ a * e i = r i • e i) ∧
    (∀ t ⊆ s, ∑ i ∈ t, e i ∈ P) ∧
    ∀ (b : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ i ∈ s, |b i| ≤ M) →
      ‖∑ i ∈ s, b i • e i‖ ≤ M

theorem finite_projection_cut {a p : R} {P : Set R}
    (ha : FiniteDiagonal a P) (hp : Projection p) :
    ∃ q ∈ P, ‖p - q‖ ≤ 2 * ‖a - p‖ := by
  obtain ⟨s,e,r,ha,he,hs,hn⟩ := ha
  let d := fun i => 1 / 2 ≤ r i
  let b : ℕ → ℝ := fun i => if d i then 1 else 0
  refine ⟨_, hs _ (Finset.filter_subset d s), ?_⟩
  have hcut := hn (fun i => r i - b i) ‖a - p‖ (norm_nonneg _) (fun i hi =>
    eigenvalue_cut hp (he i hi).1 (he i hi).2)
  have heq : ∑ i ∈ s, b i • e i = ∑ i ∈ s.filter d, e i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [b]
    split <;> simp
  simp only [sub_smul, Finset.sum_sub_distrib, ← ha, heq] at hcut
  apply (norm_sub_le_norm_sub_add_norm_sub p a _).trans
  rw [norm_sub_rev p a, two_mul]
  exact add_le_add le_rfl hcut

theorem projection_density {S P : Set R} (h : ∀ a ∈ S, FiniteDiagonal a P)
    {p : R} (hp : Projection p) (hd : p ∈ closure S) : p ∈ closure P := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨a,ha,hap⟩ := Metric.mem_closure_iff.mp hd (ε / 2) (by positivity)
  obtain ⟨q,hq,hpq⟩ := finite_projection_cut (h a ha) hp
  rw [dist_eq_norm, norm_sub_rev] at hap
  exact ⟨q,hq, by rw [dist_eq_norm]; linarith⟩

/-! §V.3. The cone and unit can live in a real self-adjoint space,
or in the ambient realification. Normality is used only through its
consequence on the indicated decreasing tails. -/

def StateOn (K : Set E) (u : E) (φ : E →L[ℝ] ℝ) : Prop :=
  ‖φ‖ ≤ 1 ∧ φ u = 1 ∧ ∀ x ∈ K, 0 ≤ φ x

def TailNull (t : ℕ → E) (n : E →L[ℝ] ℝ) : Prop :=
  Tendsto (fun m => n (t m)) atTop (𝓝 0)

theorem singular_limit (K : Set E) (u : E) (t : ℕ → E)
    (g : ℕ → E →L[ℝ] ℝ) (hg : ∀ j, StateOn K u (g j))
    (hc : ∀ m, ∀ᶠ j in atTop, g j (t m) = 1) :
    ∃ σ : E →L[ℝ] ℝ, StateOn K u σ ∧ (∀ m, σ (t m) = 1) ∧
      (∀ x, Tendsto (fun j => g j x) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (σ x))) ∧
      ∀ x r, Tendsto (fun j => g j x) atTop (𝓝 r) → σ x = r := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨σ, hσ, ht⟩ := dual_limit U g (tendsto_const_nhds (x := (1 : ℝ)))
    (Eventually.of_forall fun j => (hg j).1)
  have agree (x : E) (r : ℝ) (hr : Tendsto (fun j => g j x) atTop (𝓝 r)) : σ x = r :=
    tendsto_nhds_unique (ht x) (hr.mono_left hu)
  exact ⟨σ, ⟨hσ, agree u 1 (EventuallyEq.tendsto (Eventually.of_forall fun j => (hg j).2.1)),
    fun x hx => ge_of_tendsto (ht x) (Eventually.of_forall fun j => (hg j).2.2 x hx)⟩,
    fun m => agree _ _ (EventuallyEq.tendsto (hc m)), ht, agree⟩

theorem pure_singular {K : Set E} {u : E} {t : ℕ → E} {σ n : E →L[ℝ] ℝ}
    (hσ : StateOn K u σ) (ht : ∀ m, σ (t m) = 1)
    (hcomp : ∀ m, u - t m ∈ K)
    (horder : ∀ x : E, ∃ r : ℝ, r • u - x ∈ K)
    (hn : TailNull t n) (hdom : ∀ x ∈ K, 0 ≤ n x ∧ n x ≤ σ x) : n = 0 := by
  have hnu (m : ℕ) : n (t m) = n u := by
    have h := hdom _ (hcomp m)
    rw [map_sub, map_sub, hσ.2.1, ht] at h
    linarith
  have hz : n u = 0 := tendsto_nhds_unique
    (EventuallyEq.tendsto (Eventually.of_forall hnu)) hn
  have hle (x : E) : n x ≤ 0 := by
    obtain ⟨r, hr⟩ := horder x
    have h := (hdom _ hr).1
    rw [map_sub, map_smul, hz, smul_zero, zero_sub, neg_nonneg] at h
    exact h
  ext x
  exact le_antisymm (hle x) (by simpa using hle (-x))

/-- Uniform projection errors with witnesses, including attainment. -/
def Errors (P : Set E) (N : Set (E →L[ℝ] ℝ)) (f : E → ℝ) : Set ℝ :=
  {r | ∃ n ∈ N, ∀ p ∈ P, |f p - n p| ≤ r}

theorem exact_dual_error (P : Set E) (hp : P.Nonempty) (σ : E →L[ℝ] ℝ) :
    IsLeast (Errors P Set.univ σ) 0 := by
  refine ⟨⟨σ, Set.mem_univ _, by simp⟩, ?_⟩
  rintro r ⟨n, _, hn⟩
  obtain ⟨p, h⟩ := hp
  exact (abs_nonneg _).trans (hn p h)

theorem scaled_normal_error (P : Set E) (N : Set (E →L[ℝ] ℝ))
    (hP : ∀ p ∈ P, ‖p‖ ≤ 1) (hN : 0 ∈ N)
    {t : ℕ → E} (ht : ∀ m, t m ∈ P) (hn : ∀ n ∈ N, TailNull t n)
    {σ : E →L[ℝ] ℝ} (hσ : ‖σ‖ ≤ 1) (hc : ∀ m, σ (t m) = 1) (c : ℝ) :
    IsLeast (Errors P N (c • σ : E →L[ℝ] ℝ)) |c| := by
  constructor
  · refine ⟨0, hN, fun p hp => ?_⟩
    have h : |σ p| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (σ.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans
        (by rw [one_mul]; exact hP p hp))
    simp only [ContinuousLinearMap.zero_apply, sub_zero, ContinuousLinearMap.smul_apply,
      smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  · rintro r ⟨n, hmem, h⟩
    have hlim := (Tendsto.const_sub c (show Tendsto (fun j => n (t j)) atTop (𝓝 0)
      from hn n hmem)).abs
    rw [sub_zero] at hlim
    apply le_of_tendsto hlim
    exact Eventually.of_forall fun m => by
      simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul, hc, mul_one] using h _ (ht m)

theorem zero_defect (σ : E →L[ℝ] ℝ) (p q : E) :
    |σ (p + q) - σ p - σ q| = 0 := by simp


open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def vectorForm (v : H) : (H →L[ℂ] H) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H v)).restrictScalars ℝ)

theorem vectorForm_apply (v : H) (x : H →L[ℂ] H) :
    vectorForm v x = (⟪v, x v⟫_ℂ).re := rfl

def FormCone (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Set (H →L[ℂ] H) := {x | ∀ v, 0 ≤ vectorForm v x}

theorem vector_state {v : H} (hv : ‖v‖ = 1) :
    StateOn (FormCone H) 1 (vectorForm v) := by
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_, ?_, fun _ hx => hx v⟩
  · intro x
    rw [Real.norm_eq_abs, vectorForm_apply, one_mul]
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_inner_le_norm _ _).trans
    rw [hv, one_mul]
    simpa only [hv, mul_one] using x.le_opNorm v
  · simp [vectorForm_apply, inner_self_eq_norm_sq_to_K, hv]

theorem compact_diagonal_zero {v : ℕ → H} (hv : Orthonormal ℂ v)
    (x : H →L[ℂ] H) (hx : IsCompact (closure (x '' Metric.closedBall 0 1))) :
    Tendsto (fun j => vectorForm (v j) x) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 0) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have he : ∀ᶠ j in (U : Filter ℕ), x (v j) ∈ closure (x '' Metric.closedBall 0 1) :=
    Eventually.of_forall fun j => subset_closure ⟨v j, by
      simp [Metric.mem_closedBall, hv.norm_eq_one], rfl⟩
  obtain ⟨y, _, hy⟩ := hx.ultrafilter_le_nhds' (U.map (fun j => x (v j))) he
  have hxy : Tendsto (fun j => x (v j)) U (𝓝 y) := hy
  have hb := (hv.inner_products_summable y).tendsto_atTop_zero.mono_left hu
  have hi : Tendsto (fun j => ‖⟪v j, y⟫_ℂ‖) U (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto _).comp hb
  have hz := (tendsto_iff_norm_sub_tendsto_zero.mp hxy).add hi
  rw [zero_add] at hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => norm_nonneg _)
  intro j
  simp only [sub_zero, Real.norm_eq_abs, vectorForm_apply]
  apply (Complex.abs_re_le_norm _).trans
  apply (sub_le_iff_le_add.mp (norm_sub_norm_le _ (⟪v j, y⟫_ℂ))).trans
  rw [← inner_sub_right]
  exact add_le_add (by simpa only [hv.norm_eq_one, one_mul] using
    (norm_inner_le_norm (𝕜 := ℂ) (v j) (x (v j) - y))) le_rfl

noncomputable def cofiniteTail (v : ℕ → H) (m : ℕ) : H →L[ℂ] H :=
  1 - ∑ i ∈ Finset.range m, (innerSL ℂ (v i)).smulRight (v i)

theorem cofiniteTail_apply (v : ℕ → H) (m : ℕ) (x : H) :
    cofiniteTail v m x = x - ∑ i ∈ Finset.range m, ⟪v i, x⟫_ℂ • v i := by
  simp [cofiniteTail, ContinuousLinearMap.sum_apply]

theorem cofiniteTail_fix {v : ℕ → H} (hv : Orthonormal ℂ v) {m j : ℕ} (h : m ≤ j) :
    cofiniteTail v m (v j) = v j := by
  rw [cofiniteTail_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  rw [hv.2 (ne_of_lt ((Finset.mem_range.mp hi).trans_le h)), zero_smul]

theorem operator_singular_state {v : ℕ → H} (hv : Orthonormal ℂ v) :
    ∃ ω : (H →L[ℂ] H) →L[ℝ] ℝ, StateOn (FormCone H) 1 ω ∧
      (∀ m, ω (cofiniteTail v m) = 1) ∧
      (∀ x, Tendsto (fun j => (⟪v j, x (v j)⟫_ℂ).re)
        (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (ω x))) ∧
      ∀ x : H →L[ℂ] H, IsCompact (closure (x '' Metric.closedBall 0 1)) → ω x = 0 := by
  have h (m : ℕ) : ∀ᶠ j in atTop, vectorForm (v j) (cofiniteTail v m) = 1 := by
    filter_upwards [eventually_ge_atTop m] with j hj
    simp [vectorForm_apply, cofiniteTail_fix hv hj, inner_self_eq_norm_sq_to_K, hv.norm_eq_one]
  obtain ⟨ω,hω,ht,hl,_⟩ := singular_limit _ _ _ _
    (fun j => vector_state (hv.norm_eq_one j)) h
  exact ⟨ω,hω,ht,hl, fun x hx => tendsto_nhds_unique (hl x) (compact_diagonal_zero hv x hx)⟩


/-- Geometric tail estimate from finite union subadditivity and normal
continuity along the increasing finite joins (indexed by their length). -/
theorem cylinder_trace_bound (τ : E →L[ℝ] ℝ) (t : ℕ → E) (J : ℕ → ℕ → E)
    (h0 : ∀ m, τ (J m 0) = 0)
    (hstep : ∀ m k, τ (J m (k+1)) ≤ τ (J m k) + (1/2 : ℝ) ^ (m+k))
    (hlim : ∀ m, Tendsto (fun k => τ (J m k)) atTop (𝓝 (τ (t m)))) (m : ℕ) :
    τ (t m) ≤ 2 * (1/2 : ℝ) ^ m := by
  have h (k : ℕ) : τ (J m k) ≤ 2 * (1/2 : ℝ) ^ m - 2 * (1/2 : ℝ) ^ (m+k) := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ]
      linarith [hstep m k]
  apply le_of_tendsto (hlim m)
  exact Eventually.of_forall fun k => (h k).trans (sub_le_self _ (by positivity))

theorem small_trace_residual (τ σ : E →L[ℝ] ℝ) (t : ℕ → E)
    (ht : ∀ m, σ (t m) = 1) (hpos : ∀ m, 0 ≤ τ (t m))
    (hbound : ∀ m, τ (t m) ≤ 2 * (1/2 : ℝ) ^ m) :
    TailNull t τ ∧ Tendsto (fun m => (σ - τ) (t m)) atTop (𝓝 1) := by
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 2
  rw [mul_zero] at hz
  have h : Tendsto (fun m => τ (t m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz hpos hbound
  exact ⟨h, by simpa only [ContinuousLinearMap.sub_apply, ht, sub_zero] using h.const_sub 1⟩

omit [StarRing R] [CStarRing R] [NormOneClass R] in
/-- Cylinder conditioning. The finite tensor inputs are independence on
local elements, positivity, the compression estimate and tail inclusion.
No agreement on the closure is assumed. -/
theorem cylinder_singular_state [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (τ : R →L[ℝ] ℝ) (K localData : Set R) (e t : ℕ → R)
    (hmass : ∀ j, τ (e j) = (1/2 : ℝ) ^ j)
    (hpos : ∀ j x, x ∈ K → 0 ≤ τ (e j * x))
    (hbound : ∀ j x, |τ (e j * x)| ≤ τ (e j) * ‖x‖)
    (hcover : ∀ m j, m ≤ j → e j * t m = e j)
    (hind : ∀ x ∈ localData, ∀ᶠ j in atTop, τ (e j * x) = τ (e j) * τ x) :
    ∃ σ : R →L[ℝ] ℝ, StateOn K 1 σ ∧ (∀ m, σ (t m) = 1) ∧
      (∀ x, Tendsto (fun j => τ (e j * x) / τ (e j))
        (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (σ x))) ∧
      ∀ x ∈ closure localData, (σ - τ) x = 0 := by
  let g := fun j => (τ (e j))⁻¹ • τ.comp (ContinuousLinearMap.mul ℝ R (e j))
  have hg (j : ℕ) (x : R) : g j x = τ (e j * x) / τ (e j) := by
    simp only [g, ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', div_eq_mul_inv, mul_comm]
  have hτ (j : ℕ) : 0 < τ (e j) := by rw [hmass]; positivity
  have hs (j : ℕ) : StateOn K 1 (g j) := by
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_, ?_, ?_⟩
    · intro x
      rw [hg, Real.norm_eq_abs, abs_div, abs_of_pos (hτ j), one_mul, div_le_iff₀ (hτ j),
        mul_comm ‖x‖]
      exact hbound j x
    · rw [hg, mul_one, div_self (hτ j).ne']
    · intro x hx
      rw [hg]
      exact div_nonneg (hpos j x hx) (hτ j).le
  have hc (m : ℕ) : ∀ᶠ j in atTop, g j (t m) = 1 := by
    filter_upwards [eventually_ge_atTop m] with j hj
    rw [hg, hcover m j hj, div_self (hτ j).ne']
  obtain ⟨σ,hσ,ht,hl,ha⟩ := singular_limit K 1 t g hs hc
  refine ⟨σ,hσ,ht,fun x => by simpa only [hg] using hl x, ?_⟩
  have he : closure localData ⊆ {x | σ x = τ x} := by
    apply closure_minimal _ (isClosed_eq σ.continuous τ.continuous)
    intro x hx
    apply ha x (τ x)
    apply EventuallyEq.tendsto
    filter_upwards [hind x hx] with j hj
    rw [hg, hj, mul_comm, mul_div_cancel_right₀ _ (hτ j).ne']
  exact fun x hx => sub_eq_zero.mpr (he hx)

/-- Orthogonal projections, expressed by idempotence and symmetry of the form. -/
def OperatorProjections (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Set (H →L[ℂ] H) :=
  {p | (∀ x, p (p x) = p x) ∧ ∀ x y, ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ}

theorem cofinite_projection {v : ℕ → H} (hv : Orthonormal ℂ v) (m : ℕ) :
    cofiniteTail v m ∈ OperatorProjections H := by
  constructor
  · intro x
    rw [cofiniteTail_apply v m (cofiniteTail v m x), Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [cofiniteTail_apply, inner_sub_right, hv.inner_right_sum _ hi, sub_self, zero_smul]
  · intro x y
    rw [cofiniteTail_apply, cofiniteTail_apply, inner_sub_left, inner_sub_right, sum_inner,
      inner_sum]
    simp only [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem complex_self (x : H) : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K x

theorem projection_form {p : H →L[ℂ] H} (hp : p ∈ OperatorProjections H) (x : H) :
    ⟪x, p x⟫_ℂ = (‖p x‖ : ℂ) ^ 2 := by
  rw [← complex_self, hp.2, hp.1]

theorem operator_projection_norm {p : H →L[ℂ] H} (hp : p ∈ OperatorProjections H) :
    ‖p‖ ≤ 1 := by
  apply p.opNorm_le_bound zero_le_one
  intro x
  have h := norm_inner_le_norm (𝕜 := ℂ) x (p x)
  rw [projection_form hp, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
  rw [one_mul]
  nlinarith [norm_nonneg x, norm_nonneg (p x)]

theorem operator_complement_positive {p : H →L[ℂ] H} (hp : p ∈ OperatorProjections H) :
    1 - p ∈ FormCone H := by
  intro x
  have h := p.le_of_opNorm_le (operator_projection_norm hp) x
  rw [one_mul] at h
  rw [vectorForm_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    inner_sub_right, complex_self, projection_form hp]
  simp only [← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re]
  nlinarith [norm_nonneg (p x)]

theorem operator_order_unit (x : H →L[ℂ] H) : ∃ r : ℝ, r • (1 : H →L[ℂ] H) - x ∈ FormCone H := by
  refine ⟨‖x‖, fun y => ?_⟩
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, vectorForm_apply, vectorForm_apply,
    ContinuousLinearMap.one_apply, complex_self, ← Complex.ofReal_pow,
    Complex.ofReal_re]
  apply (le_abs_self _).trans
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  exact (mul_le_mul_of_nonneg_left (x.le_opNorm y) (norm_nonneg _)).trans (by
    rw [sq, mul_left_comm])

/-- Norm closure of finite sums of real column functionals. For a complete
orthonormal basis these are the finite-column approximants to normal forms. -/
def ColumnDual (v : ℕ → H) : Set ((H →L[ℂ] H) →L[ℝ] ℝ) :=
  closure (↑(Submodule.span ℝ {f : (H →L[ℂ] H) →L[ℝ] ℝ |
    ∃ (j : ℕ) (g : H →L[ℝ] ℝ), ∀ x, f x = g (x (v j))}) :
      Set ((H →L[ℂ] H) →L[ℝ] ℝ))

theorem cofiniteTail_kill {v : ℕ → H} (hv : Orthonormal ℂ v) {j m : ℕ} (h : j < m) :
    cofiniteTail v m (v j) = 0 := by
  rw [cofiniteTail_apply, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr h)]
  · simp [complex_self, hv.norm_eq_one]
  · intro i _ hij
    rw [hv.2 hij, zero_smul]

theorem column_tail_null {v : ℕ → H} (hv : Orthonormal ℂ v)
    {n : (H →L[ℂ] H) →L[ℝ] ℝ} (hn : n ∈ ColumnDual v) : TailNull (cofiniteTail v) n := by
  rw [TailNull, Metric.tendsto_nhds]
  intro ε hε
  unfold ColumnDual at hn
  obtain ⟨f,hf,hd⟩ := (Metric.mem_closure_iff (a := n)).mp hn ε hε
  change f ∈ Submodule.span ℝ {a : (H →L[ℂ] H) →L[ℝ] ℝ |
    ∃ (j : ℕ) (g : H →L[ℝ] ℝ), ∀ x, a x = g (x (v j))} at hf
  have hz : ∀ᶠ m in atTop, f (cofiniteTail v m) = 0 := by
    clear hd
    induction hf using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,g,hg⟩ := ha
      filter_upwards [eventually_gt_atTop j] with m hm
      rw [hg, cofiniteTail_kill hv hm, map_zero]
    | zero => simp
    | add a b _ _ ha hb =>
      filter_upwards [ha, hb] with m h₁ h₂
      simp only [ContinuousLinearMap.add_apply, h₁, h₂, zero_add]
    | smul c a _ ha =>
      filter_upwards [ha] with m h
      simp only [ContinuousLinearMap.smul_apply, h, smul_zero]
  filter_upwards [hz] with m hm
  have hd' : ‖n - f‖ < ε := (dist_eq_norm n f) ▸ hd
  rw [dist_eq_norm, ← hm, ← ContinuousLinearMap.sub_apply]
  exact ((n-f).le_opNorm _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _)
    (operator_projection_norm (cofinite_projection hv m))).trans_lt hd')

/-- Concrete operator example, with exact distances for all rescalings
and no predual identification hidden in the proof. -/
theorem operator_obstruction {v : ℕ → H} (hv : Orthonormal ℂ v) :
    ∃ ω : (H →L[ℂ] H) →L[ℝ] ℝ, StateOn (FormCone H) 1 ω ∧
      (∀ x : H →L[ℂ] H, IsCompact (closure (x '' Metric.closedBall 0 1)) → ω x = 0) ∧
      (∀ n ∈ ColumnDual v, (∀ x ∈ FormCone H, 0 ≤ n x ∧ n x ≤ ω x) → n = 0) ∧
      ∀ c : ℝ, IsLeast (Errors (OperatorProjections H) Set.univ
        (c • ω : (H →L[ℂ] H) →L[ℝ] ℝ)) 0 ∧
        IsLeast (Errors (OperatorProjections H) (ColumnDual v)
          (c • ω : (H →L[ℂ] H) →L[ℝ] ℝ)) |c| := by
  obtain ⟨ω,hω,ht,_,hk⟩ := operator_singular_state hv
  have hz : 0 ∈ ColumnDual v := by
    unfold ColumnDual
    exact subset_closure (Submodule.zero_mem _)
  refine ⟨ω,hω,hk,fun n hn => pure_singular hω ht
    (fun m => operator_complement_positive (cofinite_projection hv m))
    operator_order_unit (column_tail_null hv hn), fun c => ⟨?_, ?_⟩⟩
  · exact exact_dual_error _ ⟨_, cofinite_projection hv 0⟩ _
  · exact scaled_normal_error _ _ (fun _ hp => operator_projection_norm hp)
      hz (cofinite_projection hv) (fun _ hn => column_tail_null hv hn) hω.1 ht c

end EMG.Closure
