import EffectiveMackeyGleason.OrthogonalRows

noncomputable section
namespace EMG.OddFit

open Operator OrthogonalRows

section Path

variable {M : Type*} [CStarAlgebra M] {e p : M} {n : ℕ} {r : ℕ → M}

theorem half_row (he : Projection e) (hp : Projection p) :
    ‖e * p * (1 - e)‖ ≤ 1 / 2 := by
  have h : ‖mirror p‖ ≤ 1 := by
    have a := CStarRing.norm_self_mul_star (x := mirror p)
    rw [(mirror_self hp).star_eq, mirror_sq hp] at a
    nlinarith [projection_unit (show Projection (1 : M) from ⟨star_one _, one_mul _⟩)]
  have h' := ((norm_cut (cut_compl he) (e * mirror p)).trans
    (cut_norm he (mirror p))).trans h
  have he0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.2, sub_self]
  have eq : e * mirror p * (1 - e) = -(e * p * (1 - e) + e * p * (1 - e)) := by
    unfold mirror
    rw [mul_sub e (1 - p), mul_sub e 1, mul_one, sub_mul, sub_mul, he0]
    abel
  rw [eq, norm_neg, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h'
  linarith

def functional (e : M) (n : ℕ) (r : ℕ → M) (L : ℕ → M →L[ℝ] ℝ) : M →L[ℝ] ℝ where
  toFun x := ∑ i ∈ Finset.range n, L i (r i * x * (1 - e))
  map_add' := by intros; simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul_comm, smul_mul_assoc, Finset.mul_sum]
  cont := by fun_prop

theorem functional_zero (w : RowCuts e n r) (L : ℕ → M →L[ℝ] ℝ)
    (h : e * p * (1 - e) = 0) : functional e n r L p = 0 := by
  change ∑ i ∈ Finset.range n, L i (r i * p * (1 - e)) = 0
  apply Finset.sum_eq_zero
  intro i hi
  have eq := congrArg (fun x => r i * x) h
  simp only [← mul_assoc, w.inside (Finset.mem_range.mp hi), mul_zero] at eq
  rw [eq, map_zero]

theorem functional_norm (w : RowCuts e n r) (he : Projection e)
    (L : ℕ → M →L[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ i < n, ‖L i‖ ≤ C) :
    ‖functional e n r L‖ ≤ n * C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖∑ i ∈ Finset.range n, L i (r i * x * (1 - e))‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range n, C * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      exact ((L i).le_of_opNorm_le (hl i h) _).trans (mul_le_mul_of_nonneg_left
        ((norm_cut (cut_compl he) _).trans (cut_norm (w.proj i h) x)) hc)
    _ = _ := by simp [mul_assoc]

theorem local_step {μ G : M → ℝ} {L : M →L[ℝ] ℝ} {B boot ε : ℝ}
    (he : Projection e) (hp : Projection p) (hb : 0 ≤ B) (hε : 0 ≤ ε)
    (pair : ∃ v w, |μ p - v| ≤ (4 + boot) * ε ∧
      |μ (turn he p) - w| ≤ (4 + boot) * ε ∧
      |G (e * p * (1 - e)) - (v - w)/2| ≤ (4 + boot) * ε)
    (fit : ∀ x, e * x = x → x * e = 0 → |G x - L x| ≤ B * ε * ‖x‖) :
    |(μ p - μ (turn he p))/2 - L (e * p * (1 - e))| ≤
      (2 * (4 + boot) + B/2) * ε := by
  obtain ⟨v,w,hv,hw,hg⟩ := pair
  have hf := (fit (e * p * (1 - e)) (by simp only [← mul_assoc, he.2])
    (by simp only [mul_assoc, sub_mul, one_mul, he.2, sub_self, mul_zero])).trans
      (mul_le_mul_of_nonneg_left (half_row he hp) (by positivity))
  rw [abs_le] at hv hw hg hf ⊢
  constructor <;> linarith

theorem two_chains (w : RowCuts e n r) (he : Projection e) (hp : Projection p)
    {μ : M → ℝ} {L : ℕ → M →L[ℝ] ℝ} {B boot ε : ℝ}
    (step : ∀ i, ∀ hi : i < n, ∀ y, Projection y →
      |(μ y - μ (turn (w.proj i hi) y))/2 - L i (r i * y * (1 - r i))| ≤
        (2 * (4 + boot) + B/2) * ε) :
    |(μ p - μ (turn he p))/2 - functional e n r L p| ≤ E n B boot * ε := by
  let q := turn he p
  let z := e * p * (1 - e)
  let a := fun i => (μ (walk w p i) - μ (walk w q i))/4
  let b := fun i => L i (r i * p * (1 - e))
  have diff : p - q = (z + z) + star (z + z) := by
    rw [show q = turn he p from rfl, cross_difference he hp, two_smul, star_add]
    change (z + star z) + (z + star z) = _
    abel
  have hz : (z + z) * (1 - e) = z + z := by
    unfold z
    rw [add_mul, mul_assoc (e * p), (cut_compl he).2]
  have one (i : ℕ) (hi : i < n) :
      |a i - a (i+1) - b i| ≤ (2 * (4 + boot) + B/2) * ε := by
    have u := step i hi _ (walk_proj w hp i)
    have v := step i hi _ (walk_proj w (turn_proj he hp) i)
    have eq := congrArg (L i) (walk_row w (cut_compl he)
      (by rw [mul_sub, mul_one, he.2, sub_self]) hz diff hi)
    simp only [map_sub, mul_add, map_add, z, ← mul_assoc, w.inside hi] at eq
    unfold a b q
    rw [walk_step w p hi, walk_step w (turn he p) hi]
    unfold q at eq
    rw [abs_le] at u v ⊢
    constructor <;> linarith
  have est := Finset.abs_sum_le_sum_abs (fun i => a i - a (i+1) - b i) (Finset.range n)
  have total := est.trans (Finset.sum_le_sum
    (fun i hi => one i (Finset.mem_range.mp hi)))
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub', Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at total
  have ends : a 0 - a n = (μ p - μ (turn he p))/2 := by
    unfold a q
    rw [walk_zero, walk_zero, walk_end w he, walk_end w he, turn_twice]
    ring
  rw [ends, ← mul_assoc] at total
  exact total

end Path

section Threshold

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {m : ℕ} {ι : Type*} [Fintype ι]

def mean (x : Fin m → X) : X := (m:ℝ)⁻¹ • ∑ j, x j

theorem mean_bound {x : Fin m → ℝ} {A : ℝ} (hm : 0 < m)
    (h : ∀ j, |x j| ≤ A) : |mean x| ≤ A := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  rw [mean, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem comparison {g : X → ℝ} {D ε B T : ℝ} {p q : X} {v : Fin m → X}
    (hm : 0 < m) (L φ : X →L[ℝ] ℝ)
    (odd : |(g p - g q)/2 - L p| ≤ T * ε)
    (hp : |g p - φ p| ≤ D * ε) (hq : |g q - φ q| ≤ D * ε)
    (hv : ∀ j, |g (v j) - φ (v j)| ≤ D * ε)
    (normφ : ‖φ‖ ≤ 2 * (B + D * ε))
    (mesh : ‖(2:ℝ)⁻¹ • (p + q) - mean v‖ ≤ 1 / m) :
    |g p - mean (g ∘ v) - L p| ≤ (T + 2 * D) * ε + 2 * (B + D * ε) / m := by
  have hmean : |mean (g ∘ v) - φ (mean v)| ≤ D * ε := by
    have h := mean_bound hm hv
    simpa [mean, Function.comp_def, map_sum, Finset.sum_sub_distrib, mul_sub] using h
  have hφ := (φ.le_of_opNorm_le normφ _).trans
    (mul_le_mul_of_nonneg_left mesh ((norm_nonneg φ).trans normφ))
  rw [map_sub, map_smul, map_add, smul_eq_mul, Real.norm_eq_abs] at hφ
  rw [abs_le] at hmean hφ odd hp hq ⊢
  simp only [div_eq_mul_inv, one_mul] at hφ ⊢
  constructor <;> linarith

def splitWeight (c : ι → ℝ) (ij : ι × Fin m) : ℝ := c ij.1 / m

theorem total_weight (hm : 0 < m) (c : ι → ℝ) :
    ∑ ij : ι × Fin m, |splitWeight c ij| = ∑ i, |c i| := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [splitWeight, abs_div, abs_of_pos pos]
  field_simp

theorem split_sum (c : ι → ℝ) (v : ι → Fin m → X) :
    ∑ ij : ι × Fin m, splitWeight c ij • v ij.1 ij.2 =
      ∑ i, c i • mean (v i) := by
  rw [Fintype.sum_prod_type]
  simp only [splitWeight, mean, div_eq_mul_inv, mul_smul, Finset.smul_sum]

theorem weighted_norm {c : ι → ℝ} {x : ι → X} {A : ℝ}
    (mass : ∑ i, |c i| ≤ 1) (ha : 0 ≤ A) (hx : ∀ i, ‖x i‖ ≤ A) :
    ‖∑ i, c i • x i‖ ≤ A := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, |c i| * A := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    _ ≤ A := by rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right mass ha

theorem triangle {Y : Type*} [NormedAddCommGroup Y] (x y : Y) :
    ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
  simpa using norm_add_le (x - y) y

theorem threshold_replacement {c : ι → ℝ} {p : ι → X} {v : ι → Fin m → X}
    (g : X → ℝ) (P : X →L[ℝ] X) (L : X →L[ℝ] ℝ) {ρ A : ℝ}
    (mass : ∑ i, |c i| ≤ 1) (ha : 0 ≤ A)
    (small : ‖∑ i, c i • p i‖ ≤ ρ) (contract : ‖P‖ ≤ 1)
    (mesh : ∀ i, ‖P (p i) - mean (v i)‖ ≤ 1 / m)
    (cost : ∀ i, |g (p i) - mean (g ∘ v i) - L (p i)| ≤ A) :
    ‖∑ ij : ι × Fin m, splitWeight c ij • v ij.1 ij.2‖ ≤ ρ + 1 / m ∧
    |(∑ i, c i * g (p i)) - ∑ ij : ι × Fin m, splitWeight c ij * g (v ij.1 ij.2)| ≤
      A + ‖L‖ * ρ := by
  have residual := weighted_norm mass (by positivity) mesh
  simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum] at residual
  constructor
  · rw [split_sum]
    have first := P.le_of_opNorm_le contract (∑ i, c i • p i)
    rw [one_mul] at first
    rw [norm_sub_rev] at residual
    rw [add_comm ρ]
    exact (triangle _ _).trans (add_le_add residual (first.trans small))
  have data := weighted_norm mass ha
    (fun i => (Real.norm_eq_abs _).trans_le (cost i))
  simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum] at data
  have lin := (L.le_opNorm (∑ i, c i • p i)).trans
    (mul_le_mul_of_nonneg_left small (norm_nonneg L))
  have aux := (triangle _ _).trans (add_le_add data lin)
  have eq := split_sum c (fun i => g ∘ v i)
  simp only [smul_eq_mul, Function.comp_apply] at eq
  rw [eq]
  simpa only [smul_eq_mul, Real.norm_eq_abs] using aux

end Threshold

section Relations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {P : Set X} {g : X → ℝ}

/-- Finite signed tables of mass at most one, including the empty table. -/
def tables (P : Set X) (g : X → ℝ) : Set (X × ℝ) :=
  {z | ∃ (I : Type) (_ : Fintype I) (p : I → X) (c : I → ℝ),
    (∀ i, p i ∈ P) ∧ (∑ i, |c i|) ≤ 1 ∧ z = ∑ i, c i • (p i, g (p i))}

theorem tables_zero : (0 : X × ℝ) ∈ tables P g := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, by simp, by simp⟩

theorem tables_point {x : X} (hx : x ∈ P) {a : ℝ} (ha : |a| ≤ 1) :
    a • (x,g x) ∈ tables P g := by
  exact ⟨Unit, inferInstance, fun _ => x, fun _ => a, fun _ => hx, by simpa, by simp⟩

theorem tables_convex : Convex ℝ (tables P g) := by
  rintro _ ⟨I,fi,p,c,hp,hc,rfl⟩ _ ⟨J,fj,q,d,hq,hd,rfl⟩ a b ha hb hab
  refine ⟨I ⊕ J, inferInstance, Sum.elim p q,
    Sum.elim (fun i => a * c i) (fun j => b * d j), ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact hp i
    · exact hq j
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, abs_mul,
      abs_of_nonneg ha, abs_of_nonneg hb, ← Finset.mul_sum]
    nlinarith
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_smul, Finset.smul_sum]

def errors (P : Set X) (g : X → ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ L : X →L[ℝ] ℝ, ∀ x ∈ P, |g x - L x| ≤ b}

/-- Separation in the product avoids a dual compactness hypothesis. -/
theorem near_tables {b : ℝ} (hb : 0 < b) (bad : b ∉ errors P g) :
    (0,b) ∈ closure (tables P g) := by
  by_contra h
  obtain ⟨f,u,sep,above⟩ := geometric_hahn_banach_closed_point
    tables_convex.closure isClosed_closure h
  have hu : 0 < u := by simpa using sep _ (subset_closure tables_zero)
  let k := f (0,1)
  have decomp (x : X) (t : ℝ) : f (x,t) = f (x,0) + t * k := by
    have eq : (x,t) = (x,0) + t • ((0,1) : X × ℝ) := by ext <;> simp
    rw [eq, map_add, map_smul, smul_eq_mul]
  rw [decomp, show ((0,0) : X × ℝ) = 0 from rfl, map_zero, zero_add] at above
  have hk : 0 < k := pos_of_mul_pos_right (hu.trans above) hb.le
  apply bad
  refine ⟨hb.le, (-k⁻¹) • (f.comp (ContinuousLinearMap.inl ℝ X ℝ)), ?_⟩
  intro x hx
  have hi := sep _ (subset_closure (tables_point (g := g) hx (a := 1) (by norm_num)))
  have lo := sep _ (subset_closure (tables_point (g := g) hx (a := -1) (by norm_num)))
  rw [one_smul, decomp] at hi
  rw [neg_smul, one_smul, map_neg, decomp] at lo
  change |g x - -k⁻¹ * f (x,0)| ≤ b
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_of_pos_left hk).mp <;> field_simp <;> linarith

theorem table_upper {b : ℝ} {L : X →L[ℝ] ℝ} (hb : 0 ≤ b)
    (fit : ∀ x ∈ P, |g x - L x| ≤ b) {z : X × ℝ} (hz : z ∈ tables P g) :
    |z.2| ≤ b + ‖L‖ * ‖z.1‖ := by
  obtain ⟨I,fi,p,c,hp,hc,rfl⟩ := hz
  have u := weighted_norm hc hb (fun i => (Real.norm_eq_abs _).trans_le (fit _ (hp i)))
  simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum] at u
  have v := (triangle _ _).trans (add_le_add u (L.le_opNorm (∑ i, c i • p i)))
  simpa only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Real.norm_eq_abs] using v

def envelope (P : Set X) (g : X → ℝ) (ρ : ℝ) :=
  sSup {t : ℝ | ∃ z ∈ tables P g, ‖z.1‖ ≤ ρ ∧ t = |z.2|}

open Filter Topology

theorem finite_relations {B : ℝ} (hB : 0 ≤ B) (bound : ∀ x ∈ P, |g x| ≤ B) :
    Tendsto (envelope P g) (𝓝[>] 0) (𝓝 (sInf (errors P g))) := by
  have ne : (errors P g).Nonempty :=
    ⟨B,hB,0,fun x hx => by simpa using bound x hx⟩
  have below : BddBelow (errors P g) := ⟨0,fun _ h => h.1⟩
  let d := sInf (errors P g)
  have hd : 0 ≤ d := le_csInf ne (fun _ h => h.1)
  have lower (ρ : ℝ) (hρ : 0 < ρ) : d ≤ envelope P g ρ := by
    have bounded : BddAbove {t : ℝ | ∃ z ∈ tables P g, ‖z.1‖ ≤ ρ ∧ t = |z.2|} := by
      refine ⟨B, ?_⟩
      rintro _ ⟨z,hz,_,rfl⟩
      simpa using table_upper (L := 0) hB (fun x hx => by simpa using bound x hx) hz
    have h0 : 0 ≤ envelope P g ρ :=
      le_csSup bounded ⟨0,tables_zero,by simpa using hρ.le,by simp⟩
    by_contra! bad
    let b := (d + envelope P g ρ)/2
    have hb : 0 < b := by unfold b; linarith
    have gap : 0 < b - envelope P g ρ := by unfold b; linarith
    have miss : b ∉ errors P g := fun h =>
      (not_le_of_gt (show b < d by unfold b; linarith)) (csInf_le below h)
    obtain ⟨z,hz,distz⟩ := Metric.mem_closure_iff.mp (near_tables hb miss)
      (min ρ (b - envelope P g ρ)) (lt_min hρ gap)
    rw [dist_eq_norm, Prod.norm_def] at distz
    simp only [Prod.fst_sub, Prod.snd_sub, zero_sub, norm_neg, Real.norm_eq_abs,
      max_lt_iff, lt_min_iff] at distz
    have test : |z.2| ≤ envelope P g ρ := le_csSup bounded ⟨z,hz,distz.1.1.le,rfl⟩
    linarith [le_abs_self z.2, le_abs_self (b-z.2), distz.2.2]
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact ha.trans_le (lower ρ hρ)
  intro a ha
  obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt ne ha
  obtain ⟨hb,L,fit⟩ := hb
  have pos : 0 < (a-b)/(‖L‖+1) := div_pos (sub_pos.mpr hba) (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with ρ hρ hsmall
  change 0 < ρ at hρ
  change ρ < (a-b)/(‖L‖+1) at hsmall
  have goal : b + ‖L‖ * ρ < a := by
    linarith [(lt_div_iff₀ (by positivity : 0 < ‖L‖+1)).mp hsmall]
  refine lt_of_le_of_lt ?_ goal
  unfold envelope
  apply csSup_le
  · exact ⟨0,0,tables_zero,by simpa using hρ.le,by simp⟩
  rintro _ ⟨z,hz,small,rfl⟩
  exact (table_upper hb fit hz).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left small (norm_nonneg L)))

end Relations

section Uniform

variable {M : Type*} [CStarAlgebra M] {e : M} {n : ℕ} {r : ℕ → M}

theorem odd_fit (w : RowCuts e n r) (he : Projection e)
    {μ G : M → ℝ} {B boot ε C : ℝ} (hb : 0 ≤ B) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (growth : Growth G C)
    (pair : ∀ i, ∀ hi : i < n, ∀ p, Projection p →
      ∃ v t, |μ p - v| ≤ (4 + boot) * ε ∧
        |μ (turn (w.proj i hi) p) - t| ≤ (4 + boot) * ε ∧
        |G (r i * p * (1 - r i)) - (v - t)/2| ≤ (4 + boot) * ε)
    (rows : ∀ i < n, ∃ L : M →L[ℝ] ℝ,
      Growth (fun x => G (r i * x * (1 - r i)) - L x) (B * ε)) :
    ∃ F : M →L[ℝ] ℝ, ‖F‖ ≤ n * (C + B * ε) ∧
      (∀ p, e*p*(1-e) = 0 → F p = 0) ∧
      ∀ p, Projection p → |(μ p - μ (turn he p))/2 - F p| ≤ E n B boot * ε := by
  classical
  choose! L hl using rows
  refine ⟨functional e n r L, functional_norm w he L (by positivity) ?_,
    fun _ h => functional_zero w L h, ?_⟩
  · intro i hi
    have h := w.proj i hi
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have u := (growth (r i * x * (1 - r i))).trans (mul_le_mul_of_nonneg_left
      ((norm_cut (cut_compl h) _).trans (cut_norm h x)) hc)
    have v : |G (r i * x * (1 - r i)) - L i x| ≤ B*ε*‖x‖ := hl i hi x
    rw [Real.norm_eq_abs, abs_le]
    rw [abs_le] at u v
    constructor <;> linarith
  intro p hp
  apply two_chains w he hp
  intro i hi y hy
  apply local_step (w.proj i hi) hy hb hε (pair i hi y hy)
  intro x hx hxe
  simpa only [hx,mul_sub,mul_one,hxe,sub_zero] using hl i hi x

end Uniform

section Mesh

def threshold {m : ℕ} (t : ℝ) (j : Fin m) : ℝ :=
  if ((j.val : ℝ) + 1) / m ≤ t then 1 else 0

theorem threshold_floor {m : ℕ} {t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hu : t ≤ 1) :
    mean (threshold (m := m) t) = (⌊t * m⌋₊ : ℝ) / m := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have hn : ⌊t * m⌋₊ ≤ m := Nat.floor_le_of_le (by nlinarith)
  have eq : (Finset.range m).filter (fun j : ℕ => ((j:ℝ) + 1) / m ≤ t) =
      Finset.range ⌊t * m⌋₊ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, div_le_iff₀ pos]
    rw [← Nat.cast_add_one, ← Nat.le_floor_iff (by positivity : 0 ≤ t * m)]
    omega
  unfold mean threshold
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if ((j : ℝ) + 1) / m ≤ t then (1:ℝ) else 0),
    Finset.sum_boole,eq,Finset.card_range,smul_eq_mul,inv_mul_eq_div]

theorem threshold_mesh {m : ℕ} {t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |t - mean (threshold (m := m) t)| ≤ 1 / m := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  rw [threshold_floor hm ht hu, abs_of_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ pos).mpr (Nat.floor_le (by positivity))))]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ pos]
  linarith [Nat.lt_floor_add_one (t*m)]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem spectral_mesh {m : ℕ} (hm : 0 < m) {x : X} {v : Fin m → X}
    (S : Set (X →L[ℝ] ℝ))
    (norming : ∀ z : X, ∀ b : ℝ, 0 ≤ b → (∀ f ∈ S, |f z| ≤ b) → ‖z‖ ≤ b)
    (law : ∀ f ∈ S, 0 ≤ f x ∧ f x ≤ 1 ∧ ∀ j, f (v j) = threshold (f x) j) :
    ‖x - mean v‖ ≤ 1 / m := by
  apply norming _ _ (by positivity)
  intro f hf
  obtain ⟨ht,hu,values⟩ := law f hf
  simpa only [mean,map_sub,map_smul,map_sum,values] using threshold_mesh (t := f x) hm ht hu

end Mesh

section Tables

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} [Fintype ι] {m : ℕ}

theorem replace_table {c : ι → ℝ} {p q : ι → X} {v : ι → Fin m → X}
    (hm : 0 < m) (g : X → ℝ) (P : X →L[ℝ] X) (L : X →L[ℝ] ℝ)
    {ρ B D T ε : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D) (ht : 0 ≤ T) (hε : 0 ≤ ε)
    (mass : ∑ i, |c i| ≤ 1) (small : ‖∑ i, c i • p i‖ ≤ ρ)
    (contract : ‖P‖ ≤ 1) (avg : ∀ i, P (p i) = (2:ℝ)⁻¹ • (p i + q i))
    (mesh : ∀ i, ‖P (p i) - mean (v i)‖ ≤ 1 / m)
    (odd : ∀ i, |(g (p i) - g (q i))/2 - L (p i)| ≤ T * ε)
    (pair : ∀ i, ∃ φ : X →L[ℝ] ℝ, ‖φ‖ ≤ 2 * (B + D * ε) ∧
      |g (p i) - φ (p i)| ≤ D * ε ∧ |g (q i) - φ (q i)| ≤ D * ε ∧
      ∀ j, |g (v i j) - φ (v i j)| ≤ D * ε) :
    (∑ ij : ι × Fin m, |splitWeight c ij|) ≤ 1 ∧
    ‖∑ ij : ι × Fin m, splitWeight c ij • v ij.1 ij.2‖ ≤ ρ + 1 / m ∧
    |(∑ i, c i * g (p i)) - ∑ ij : ι × Fin m, splitWeight c ij * g (v ij.1 ij.2)| ≤
      (T + 2 * D) * ε + 2 * (B + D * ε) / m + ‖L‖ * ρ := by
  refine ⟨(total_weight hm c).trans_le mass,
    threshold_replacement g P L mass (by positivity) small contract mesh ?_⟩
  intro i
  obtain ⟨φ,normφ,hp,hq,hv⟩ := pair i
  exact comparison hm L φ (odd i) hp hq hv normφ (by rw [← avg]; exact mesh i)

end Tables

end EMG.OddFit
