import EffectiveMackeyGleason.Tower

open Matrix Filter Topology EMG.Closure EMG.Tower
open scoped Kronecker
namespace EMG.Cylinder

variable {R : Type*} [CStarAlgebra R]

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def site (T : Chain R) (n : ℕ) (b : Two) : R :=
  T.incl (n+1) (tensor (1 : Block n) b)

theorem site_mul (T : Chain R) (n : ℕ) (a b : Two) :
    site T n a * site T n b = site T n (a*b) := by
  unfold site
  rw [← map_mul, tensor_mul, one_mul]

theorem site_add (T : Chain R) (n : ℕ) (a b : Two) :
    site T n (a+b) = site T n a + site T n b := by
  unfold site tensor
  rw [kronecker_add, map_add, map_add]

theorem site_one (T : Chain R) (n : ℕ) : site T n 1 = 1 := by
  unfold site
  rw [tensor_one,map_one]

theorem site_comm (T : Chain R) (n : ℕ) (b : Two) {x : R} (hx : x ∈ stages T n) :
    site T n b * x = x * site T n b := by
  obtain ⟨a,rfl⟩ := hx
  rw [← T.compat n a]
  unfold site
  rw [← map_mul, ← map_mul, tensor_mul, tensor_mul, one_mul, mul_one, one_mul, mul_one]

noncomputable def bit (T : Chain R) (n : ℕ) : R := site T n (stdBasisMatrix 0 0 1)

theorem bit_projection (T : Chain R) (n : ℕ) : Projection (bit T n) := by
  constructor
  · change star (bit T n) = _
    unfold bit site
    rw [← map_star,tensor_star,star_one]
    have h : star (stdBasisMatrix 0 0 1 : Two) = stdBasisMatrix 0 0 1 := by
      ext i j
      simp [stdBasisMatrix,and_comm]
    rw [h]
  · simp only [bit,site_mul,StdBasisMatrix.mul_same,one_mul]

theorem half (T : Chain R) (τ : R →L[ℝ] ℝ) (hτ : ∀ x y, τ (x*y) = τ (y*x))
    (n : ℕ) {x : R} (hx : x ∈ stages T n) :
    τ (bit T n * x) = (1/2 : ℝ) * τ x := by
  let u : Two := stdBasisMatrix 0 1 1
  let v : Two := stdBasisMatrix 1 0 1
  have h := hτ (site T n u) (site T n v * x)
  rw [← mul_assoc,site_mul,mul_assoc,← site_comm T n u hx,← mul_assoc,site_mul] at h
  have he : u*v + v*u = 1 := by
    simp only [u,v,StdBasisMatrix.mul_same, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [stdBasisMatrix, Matrix.one_apply]
  have hs := congrArg (fun y => τ (site T n y * x)) he
  dsimp only at hs
  rw [site_add, add_mul, map_add, site_one, one_mul, ← h] at hs
  rw [show bit T n = site T n (u*v) by simp [u,v,bit]]
  linarith

noncomputable def block (T : Chain R) (j : ℕ) : ℕ → R
  | 0 => 1
  | k+1 => bit T (j+k) * block T j k

noncomputable def event (T : Chain R) (j : ℕ) := block T j j

theorem block_mem (T : Chain R) (j k : ℕ) : block T j k ∈ stages T (j+k) := by
  induction k with
  | zero => exact ⟨1,map_one _⟩
  | succ k ih =>
    have h := nested T (Nat.le_succ (j+k)) ih
    obtain ⟨a,ha⟩ := h
    rw [block,← ha]
    exact ⟨_,map_mul _ _ _⟩

theorem block_trace (T : Chain R) (τ : R →L[ℝ] ℝ) (hτ : ∀ x y, τ (x*y) = τ (y*x))
    (j k : ℕ) {x : R} (hx : x ∈ stages T j) :
    τ (block T j k * x) = (1/2 : ℝ)^k * τ x := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have hm : block T j k * x ∈ stages T (j+k) := by
      obtain ⟨a,ha⟩ := block_mem T j k
      obtain ⟨b,hb⟩ := nested T (Nat.le_add_right j k) hx
      exact ⟨a*b,by rw [map_mul,ha,hb]⟩
    rw [block,mul_assoc,half T τ hτ _ hm,ih,pow_succ']
    ring

theorem mass (T : Chain R) (τ : R →L[ℝ] ℝ) (h1 : τ 1 = 1)
    (hτ : ∀ x y, τ (x*y) = τ (y*x)) (j : ℕ) :
    τ (event T j) = (1/2 : ℝ)^j := by
  simpa [event,h1] using block_trace T τ hτ j j (x := 1) ⟨1,map_one _⟩

theorem independent (T : Chain R) (τ : R →L[ℝ] ℝ) (h1 : τ 1 = 1)
    (hτ : ∀ x y, τ (x*y) = τ (y*x)) (x : R) (hx : x ∈ core T) :
    ∀ᶠ j in atTop, τ (event T j * x) = τ (event T j) * τ x := by
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
  filter_upwards [eventually_ge_atTop k] with j hj
  rw [mass T τ h1 hτ]
  exact block_trace T τ hτ j j (nested T hj hk)

theorem product {p q : R} (hp : Projection p) (hq : Projection q)
    (hc : p*q = q*p) : Projection (p*q) := by
  constructor
  · change star _ = _
    rw [StarMul.star_mul,hp.1.star_eq,hq.1.star_eq,hc]
  · rw [← mul_assoc,mul_assoc p q p,← hc,← mul_assoc,hp.2,mul_assoc,hq.2]

theorem complement {p : R} (hp : Projection p) : Projection (1-p) := by
  constructor
  · change star _ = _
    rw [star_sub,star_one,hp.1.star_eq]
  · rw [sub_mul,one_mul,mul_sub,mul_one,hp.2,sub_self,sub_zero]

theorem event_projection (T : Chain R) (j : ℕ) : Projection (event T j) := by
  suffices ∀ k, Projection (block T j k) from this j
  intro k
  induction k with
  | zero => exact ⟨star_one _,one_mul _⟩
  | succ k ih =>
    exact product (bit_projection T _) ih (site_comm T _ _ (block_mem T j k))

theorem bits_commute (T : Chain R) (i j : ℕ) : Commute (bit T i) (bit T j) := by
  rcases lt_trichotomy i j with h|h|h
  · exact (site_comm T j _ (nested T h (show bit T i ∈ stages T (i+1) from ⟨_,rfl⟩))).symm
  · rw [h]
  · exact site_comm T i _ (nested T h (show bit T j ∈ stages T (j+1) from ⟨_,rfl⟩))

theorem events_commute (T : Chain R) (i j : ℕ) : Commute (event T i) (event T j) := by
  have h (l k : ℕ) : Commute (bit T l) (block T j k) := by
    induction k with
    | zero => exact Commute.one_right _
    | succ k ih => exact (bits_commute T l _).mul_right ih
  suffices ∀ k, Commute (block T i k) (block T j j) from this i
  intro k
  induction k with
  | zero => exact Commute.one_left _
  | succ k ih => exact (h _ _).mul_left ih

noncomputable def joins (T : Chain R) (m : ℕ) : ℕ → R
  | 0 => 0
  | k+1 => 1 - (1 - joins T m k) * (1 - event T (m+k))

theorem join_comm (T : Chain R) (m k j : ℕ) : Commute (joins T m k) (event T j) := by
  induction k with
  | zero => exact Commute.zero_left _
  | succ k ih =>
    exact (Commute.one_left _).sub_left (((Commute.one_left _).sub_left ih).mul_left
      ((Commute.one_left _).sub_left (events_commute T _ _)))

theorem join_projection (T : Chain R) (m k : ℕ) : Projection (joins T m k) := by
  induction k with
  | zero => exact ⟨star_zero _,zero_mul _⟩
  | succ k ih =>
    apply complement (product (complement ih) (complement (event_projection T (m+k))) _)
    rw [sub_mul,one_mul,mul_sub,mul_one,(join_comm T m k (m+k)).eq]
    noncomm_ring

theorem join_cover (T : Chain R) (m j k : ℕ) (hm : m ≤ j) (hk : j < m+k) :
    event T j * joins T m k = event T j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [joins,mul_sub,mul_one]
    suffices event T j * ((1 - joins T m k) * (1 - event T (m+k))) = 0 by
      rw [this,sub_zero]
    by_cases h : j < m+k
    · rw [← mul_assoc,mul_sub (event T j) 1 (joins T m k),mul_one,ih h,sub_self,zero_mul]
    · have he : j = m+k := by omega
      subst j
      rw [← mul_assoc,mul_sub (event T (m+k)) 1 (joins T m k),mul_one,← (join_comm T m k (m+k)).eq,sub_mul,
        mul_assoc,mul_sub,mul_one,(event_projection T _).2,sub_self,mul_zero,sub_zero]

structure TraceData (τ : R →L[ℝ] ℝ) : Prop where
  unit : τ 1 = 1
  cyclic : ∀ x y, τ (x*y) = τ (y*x)
  symmetric : ∀ x, τ (star x) = τ x
  positive : ∀ x, 0 ≤ τ (star x * x)

variable {τ : R →L[ℝ] ℝ}

theorem trace_nonneg (h : TraceData τ) {x : R} (hp : Projection x) : 0 ≤ τ x := by
  simpa only [hp.1.star_eq,hp.2] using h.positive x

theorem join_step (T : Chain R) (h : TraceData τ) (m k : ℕ) :
    τ (joins T m (k+1)) ≤ τ (joins T m k) + (1/2 : ℝ)^(m+k) := by
  have hn := trace_nonneg h (product (join_projection T m k) (event_projection T (m+k))
    (join_comm T m k (m+k)).eq)
  rw [joins,sub_mul,one_mul,mul_sub,mul_one,map_sub,map_sub,map_sub,map_sub,
    mass T τ h.unit h.cyclic]
  linarith

theorem positive_upper (l : R →L[ℝ] ℝ) (hs : ∀ x, l (star x) = l x)
    (hp : ∀ x, 0 ≤ l (star x * x)) (x : R) :
    l x ≤ ((l 1 + ‖l‖)/2) * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hp (‖x‖ • (1 : R) - x)
  have he : star (‖x‖ • (1 : R)) = ‖x‖ • (1 : R) := by
    rw [← Complex.coe_smul,star_smul,Complex.star_def,Complex.conj_ofReal,star_one]
  rw [star_sub,he,sub_mul,mul_sub,mul_sub,smul_mul_assoc,one_mul,
    smul_mul_assoc,one_mul,mul_smul_comm,mul_one,map_sub,map_sub,map_sub,
    map_smul,map_smul,map_smul,map_smul,hs] at h
  simp only [smul_eq_mul] at h
  have hb := l.le_opNorm (star x * x)
  rw [CStarRing.norm_star_mul_self, Real.norm_eq_abs] at hb
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  linarith [(le_abs_self _).trans hb]

theorem positive_norm (l : R →L[ℝ] ℝ) (hs : ∀ x, l (star x) = l x)
    (hp : ∀ x, 0 ≤ l (star x * x)) :
    ‖l‖ ≤ l 1 := by
  have h0 : 0 ≤ l 1 := by simpa using hp 1
  have h : ‖l‖ ≤ (l 1 + ‖l‖)/2 := by
    apply l.opNorm_le_bound (by positivity)
    intro x
    rw [Real.norm_eq_abs,abs_le]
    have hn := positive_upper l hs hp (-x)
    rw [map_neg,norm_neg] at hn
    exact ⟨by linarith,positive_upper l hs hp x⟩
  linarith

noncomputable def sand (τ : R →L[ℝ] ℝ) (y : R) : R →L[ℝ] ℝ :=
  τ.comp ((ContinuousLinearMap.mul ℝ R (star y)).comp
    ((ContinuousLinearMap.mul ℝ R).flip y))

theorem sand_apply (y x : R) : sand τ y x = τ (star y * (x*y)) := rfl

theorem sand_bound (h : TraceData τ) (y x : R) :
    |τ (star y * (x*y))| ≤ τ (star y * y) * ‖x‖ := by
  have hs (z : R) : sand τ y (star z) = sand τ y z := by
    rw [sand_apply,sand_apply,← h.symmetric (star y * (z*y)),StarMul.star_mul,
      StarMul.star_mul,star_star,mul_assoc]
  have hp (z : R) : 0 ≤ sand τ y (star z * z) := by
    rw [sand_apply,mul_assoc,← mul_assoc, ← StarMul.star_mul]
    exact h.positive _
  have hb := (sand τ y).le_of_opNorm_le (positive_norm _ hs hp) x
  rwa [sand_apply,sand_apply,Real.norm_eq_abs,one_mul] at hb

theorem compress (h : TraceData τ) {p : R} (hp : Projection p) (x : R) :
    τ (star p * (x*p)) = τ (p*x) := by
  rw [hp.1.star_eq,← mul_assoc,h.cyclic _ p,← mul_assoc,hp.2]

def cone (τ : R →L[ℝ] ℝ) : Set R := {x | ∀ y, 0 ≤ τ (star y * (x*y))}

theorem order_unit (h : TraceData τ) (x : R) : ∃ r : ℝ, r • (1:R) - x ∈ cone τ := by
  refine ⟨‖x‖,fun y => ?_⟩
  rw [sub_mul,smul_mul_assoc,one_mul,mul_sub,mul_smul_comm,map_sub,map_smul,
    smul_eq_mul,sub_nonneg,mul_comm]
  exact (le_abs_self _).trans (sand_bound h y x)

theorem projection_cone (h : TraceData τ) {p : R} (hp : Projection p) : p ∈ cone τ := by
  intro y
  have he := h.positive (p*y)
  rwa [StarMul.star_mul,hp.1.star_eq,mul_assoc,← mul_assoc p p,hp.2] at he

theorem compress_bound (h : TraceData τ) {p : R} (hp : Projection p) (x : R) :
    |τ (p*x)| ≤ τ p * ‖x‖ := by
  have he := sand_bound h p x
  rwa [compress h hp,hp.1.star_eq,hp.2] at he

/-- Sequential completeness and normal continuity of the trace. -/
def IncreasingSup (τ : R →L[ℝ] ℝ) : Prop :=
  ∀ a : ℕ → R, (∀ k, Projection (a k)) → (∀ k, a k * a (k+1) = a k) →
    ∃ p, Projection p ∧ (∀ k, a k * p = a k) ∧
      (∀ q, Projection q → (∀ k, a k * q = a k) → p * q = p) ∧
      Tendsto (fun k => τ (a k)) atTop (𝓝 (τ p))

theorem join_increasing (T : Chain R) (m k : ℕ) :
    joins T m k * joins T m (k+1) = joins T m k := by
  rw [joins,mul_sub,mul_one,← mul_assoc,mul_sub (joins T m k) 1 (joins T m k),mul_one,
    (join_projection T m k).2,sub_self,zero_mul,sub_zero]

theorem join_below (T : Chain R) (m : ℕ) {p : R} (hp : ∀ j, m ≤ j → event T j * p = event T j)
    (k : ℕ) : joins T m k * p = joins T m k := by
  induction k with
  | zero => simp [joins]
  | succ k ih =>
    rw [joins,sub_mul (1:R) (joins T m k),one_mul,mul_sub,mul_one,
      sub_mul,one_mul,sub_mul,sub_mul,one_mul,sub_mul,ih,mul_assoc,hp _ (Nat.le_add_right _ _)]
    abel

theorem below_trans {a b c : R} (hab : a*b = a) (hbc : b*c = b) : a*c = a := by
  calc
    _ = (a*b)*c := by rw [hab]
    _ = _ := by rw [mul_assoc,hbc,hab]

theorem tails (T : Chain R) (h : TraceData τ) (hs : IncreasingSup τ) :
    ∃ t : ℕ → R, (∀ m, Projection (t m)) ∧
      (∀ m j, m ≤ j → event T j * t m = event T j) ∧
      (∀ m, t (m+1) * t m = t (m+1)) ∧
      (∀ m, τ (t m) ≤ 2 * (1/2 : ℝ)^m) ∧
      ∀ m q, Projection q → (∀ j, m ≤ j → event T j * q = event T j) → t m * q = t m := by
  choose t ht hc hl hlim using fun m => hs (joins T m) (join_projection T m)
    (join_increasing T m)
  have cover (m j : ℕ) (hm : m ≤ j) : event T j * t m = event T j :=
    below_trans (join_cover T m j (j+1) hm (by omega)) (hc m _)
  refine ⟨t,ht,cover,?_,cylinder_trace_bound τ t (joins T) (by simp [joins])
    (join_step T h) hlim,?_⟩
  · intro m
    exact hl _ _ (ht m) (join_below T _ (fun j hj => cover m j (by omega)))
  · exact fun m q hq he => hl _ _ hq (join_below T m he)

/-- Norm closure of forms with a bounded trace density. -/
def traceDual (τ : R →L[ℝ] ℝ) : Set (R →L[ℝ] ℝ) :=
  closure (Set.range fun y : R => τ.comp ((ContinuousLinearMap.mul ℝ R).flip y))

theorem zero_traceDual (τ : R →L[ℝ] ℝ) : 0 ∈ traceDual τ := by
  apply subset_closure
  refine ⟨0,?_⟩
  ext x
  change τ (x*0) = 0
  rw [mul_zero,map_zero]

theorem projection_le {x : R} (hx : Projection x) : ‖x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (projection_norm hx h).le

theorem density_null (h : TraceData τ) {t : ℕ → R} (ht : ∀ m, Projection (t m))
    (hz : TailNull t τ) (n : R →L[ℝ] ℝ) (hn : n ∈ traceDual τ) : TailNull t n := by
  rw [TailNull,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_,⟨y,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hn (ε/2) (by positivity)
  let g := τ.comp ((ContinuousLinearMap.mul ℝ R).flip y)
  have hdist : ‖n-g‖ < ε/2 := by rw [← dist_eq_norm]; exact hd
  have he := Tendsto.mul_const ‖y‖ hz
  rw [zero_mul] at he
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε))] with m hm
  have h₁ : ‖(n-g) (t m)‖ < ε/2 := ((n-g).le_opNorm _).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) (projection_le (ht m))).trans_lt hdist)
  have h₂ : ‖g (t m)‖ < ε/2 := by
    rw [Real.norm_eq_abs]
    exact (compress_bound h (ht m) y).trans_lt hm
  rw [dist_zero_right]
  have hi := norm_add_le ((n-g) (t m)) (g (t m))
  rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at hi
  rw [ContinuousLinearMap.sub_apply] at h₁
  linarith
/-- The state, agreement, residual and exact scaled distance use the same tails. -/
theorem obstruction (T : Chain R) (h : TraceData τ) (hs : IncreasingSup τ) :
    ∃ (t : ℕ → R) (σ : R →L[ℝ] ℝ),
      (∀ m, Projection (t m)) ∧ (∀ m, t (m+1) * t m = t (m+1)) ∧
      (∀ m, τ (t m) ≤ 2 * (1/2 : ℝ)^m) ∧
      (∀ m, σ (t m) = 1) ∧ StateOn (cone τ) 1 σ ∧
      (∀ x, Tendsto (fun j => τ (event T j * x) / τ (event T j))
        (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (σ x))) ∧
      (∀ x ∈ closure (core T), (σ - τ) x = 0) ∧
      TailNull t τ ∧ Tendsto (fun m => (σ - τ) (t m)) atTop (𝓝 1) ∧
      (∀ n ∈ traceDual τ, (∀ x ∈ cone τ, 0 ≤ n x ∧ n x ≤ σ x) → n = 0) ∧
      ∀ c : ℝ, IsLeast (Errors {p : R | Projection p} Set.univ
        (c • σ : R →L[ℝ] ℝ)) 0 ∧
        IsLeast (Errors {p : R | Projection p} (traceDual τ)
          (c • σ : R →L[ℝ] ℝ)) |c| := by
  obtain ⟨t,ht,hc,hd,hb,_⟩ := tails T h hs
  have hp (j : ℕ) (x : R) (hx : x ∈ cone τ) : 0 ≤ τ (event T j * x) := by
    rw [← compress h (event_projection T j)]
    exact hx _
  obtain ⟨σ,hσ,hv,hu,ha⟩ := cylinder_singular_state τ (cone τ) (core T) (event T) t
    (mass T τ h.unit h.cyclic) hp (fun j => compress_bound h (event_projection T j))
    hc (independent T τ h.unit h.cyclic)
  obtain ⟨hz,hr⟩ := small_trace_residual τ σ t hv (fun m => trace_nonneg h (ht m)) hb
  refine ⟨t,σ,ht,hd,hb,hv,hσ,hu,ha,hz,hr,?_,fun c => ⟨?_,?_⟩⟩
  · exact fun n hn => pure_singular hσ hv
      (fun m => projection_cone h (complement (ht m))) (order_unit h) (density_null h ht hz n hn)
  · exact exact_dual_error {p : R | Projection p} ⟨t 0,ht 0⟩ (c • σ)
  · exact scaled_normal_error _ _ (fun _ hx => projection_le hx) (zero_traceDual τ)
      ht (density_null h ht hz) hσ.1 hv c

/-- Continuity from above on projection sequences with zero infimum. -/
def orderDual (R : Type*) [CStarAlgebra R] : Set (R →L[ℝ] ℝ) :=
  {n | ∀ t : ℕ → R, (∀ m, Projection (t m)) → (∀ m, t (m+1) * t m = t (m+1)) →
    (∀ q, Projection q → (∀ m, q * t m = q) → q = 0) → TailNull t n}

theorem reverse_product {p q : R} (hp : Projection p) (hq : Projection q)
    (h : p * q = p) : q * p = p := by
  simpa only [StarMul.star_mul,hp.1.star_eq,hq.1.star_eq] using congrArg star h

theorem gap {p q : R} (hp : Projection p) (hq : Projection q)
    (h : p * q = p) : Projection (q - p) := by
  constructor
  · change star _ = _
    rw [star_sub,hp.1.star_eq,hq.1.star_eq]
  · rw [sub_mul,mul_sub,mul_sub,hq.2,hp.2,h,reverse_product hp hq h,sub_self,sub_zero]

theorem order_obstruction (T : Chain R) (h : TraceData τ) (hs : IncreasingSup τ)
    (hf : ∀ p, Projection p → τ p = 0 → p = 0) :
    ∃ σ : R →L[ℝ] ℝ, StateOn (cone τ) 1 σ ∧
      (∀ x ∈ closure (core T), σ x = τ x) ∧
      (∀ n ∈ orderDual R, (∀ x ∈ cone τ, 0 ≤ n x ∧ n x ≤ σ x) → n = 0) ∧
      ∀ c : ℝ, IsLeast (Errors {p : R | Projection p} Set.univ
        (c • σ : R →L[ℝ] ℝ)) 0 ∧
        IsLeast (Errors {p : R | Projection p} (orderDual R)
          (c • σ : R →L[ℝ] ℝ)) |c| := by
  obtain ⟨t,σ,ht,hd,_,hv,hσ,_,ha,hz,_,_,he⟩ := obstruction T h hs
  have hi (q : R) (hq : Projection q) (hc : ∀ m, q * t m = q) : q = 0 := by
    apply hf _ hq
    refine le_antisymm (ge_of_tendsto hz (Eventually.of_forall fun m => ?_))
      (trace_nonneg h hq)
    have hb := trace_nonneg h (gap hq (ht m) (hc m))
    rwa [map_sub,sub_nonneg] at hb
  have hn : ∀ n ∈ orderDual R, TailNull t n := fun _ hn => hn t ht hd hi
  have h0 : 0 ∈ orderDual R := by
    intro a _ _ _
    exact tendsto_const_nhds
  exact ⟨σ,hσ,fun x hx => sub_eq_zero.mp (ha x hx),
    fun n hmem => pure_singular hσ hv (fun m => projection_cone h (complement (ht m)))
      (order_unit h) (hn n hmem), fun c => ⟨(he c).1,
      scaled_normal_error _ _ (fun _ hx => projection_le hx) h0 ht hn hσ.1 hv c⟩⟩

/-- The nested zero prefixes have alternating gaps of total mass one third. -/
noncomputable def zeros (T : Chain R) (n : ℕ) := block T 0 n

theorem zeros_projection (T : Chain R) (n : ℕ) : Projection (zeros T n) := by
  unfold zeros
  induction n with
  | zero => exact ⟨star_one _,one_mul _⟩
  | succ n ih => exact product (bit_projection T _) ih (site_comm T _ _ (block_mem T 0 n))

theorem zeros_down (T : Chain R) (n : ℕ) : zeros T (n+1) * zeros T n = zeros T (n+1) := by
  change bit T (0+n) * zeros T n * zeros T n = bit T (0+n) * zeros T n
  rw [mul_assoc,(zeros_projection T n).2]

theorem zeros_trace (T : Chain R) (h : TraceData τ) (n : ℕ) :
    τ (zeros T n) = (1/2 : ℝ)^n := by
  simpa [zeros,h.unit] using block_trace T τ h.cyclic 0 n (x := 1) ⟨1,map_one _⟩

noncomputable def thirds (T : Chain R) : ℕ → R
  | 0 => 0
  | n+1 => thirds T n + (zeros T (2*n+1) - zeros T (2*n+2))

theorem vanish_right {a b c : R} (h : a*b = 0) (he : b*c = c) : a*c = 0 := by
  rw [← he,← mul_assoc,h,zero_mul]

theorem disjoint_prefix (T : Chain R) (n : ℕ) :
    thirds T n * zeros T (2*n) = 0 := by
  induction n with
  | zero => simp [thirds]
  | succ n ih =>
    have h₁ := reverse_product (zeros_projection T _) (zeros_projection T _) (zeros_down T (2*n))
    have h₂ := reverse_product (zeros_projection T _) (zeros_projection T _) (zeros_down T (2*n+1))
    have he : thirds T n * zeros T (2*n+2) = 0 := by
      exact vanish_right (vanish_right ih h₁) h₂
    rw [thirds,Nat.mul_succ,add_mul,he,zero_add,sub_mul,h₂,(zeros_projection T _).2,sub_self]

theorem thirds_step (T : Chain R) (n : ℕ) (hp : Projection (thirds T n)) :
    Projection (thirds T (n+1)) ∧ thirds T n * thirds T (n+1) = thirds T n := by
  let a := thirds T n
  let b := zeros T (2*n+1) - zeros T (2*n+2)
  have hb : Projection b := gap (zeros_projection T _) (zeros_projection T _) (zeros_down T _)
  have hz : a * b = 0 := by
    have h₁ := reverse_product (zeros_projection T _) (zeros_projection T _) (zeros_down T (2*n))
    have h₂ := reverse_product (zeros_projection T _) (zeros_projection T _) (zeros_down T (2*n+1))
    unfold a b
    have he := vanish_right (disjoint_prefix T n) h₁
    rw [mul_sub,he,vanish_right he h₂,sub_self]
  have hz' : b * a = 0 := by
    simpa only [StarMul.star_mul,hb.1.star_eq,hp.1.star_eq,star_zero,a] using congrArg star hz
  change Projection (a+b) ∧ a*(a+b) = a
  change Projection a at hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · change star _ = _
    rw [star_add,hp.1.star_eq,hb.1.star_eq]
  · rw [add_mul,mul_add,mul_add,hz,hz',hp.2,hb.2,add_zero,zero_add]
  · rw [mul_add,hp.2,hz,add_zero]

theorem thirds_projection (T : Chain R) (n : ℕ) : Projection (thirds T n) := by
  induction n with
  | zero => exact ⟨star_zero _,zero_mul _⟩
  | succ n ih => exact (thirds_step T n ih).1

theorem thirds_trace (T : Chain R) (h : TraceData τ) (n : ℕ) :
    τ (thirds T n) = (1 - (1/4 : ℝ)^n) / 3 := by
  induction n with
  | zero => simp [thirds]
  | succ n ih =>
    rw [thirds,map_add,map_sub,ih,zeros_trace T h,zeros_trace T h,pow_add,pow_add,
      pow_mul,show (1/2 : ℝ)^2 = 1/4 by norm_num,pow_succ]
    ring

theorem third_exists (T : Chain R) (h : TraceData τ) (hs : IncreasingSup τ) :
    ∃ p, Projection p ∧ τ p = 1/3 ∧ ∀ q ∈ projections T, ‖p - q‖ = 1 := by
  obtain ⟨p,hp,_,_,hl⟩ := hs (thirds T) (thirds_projection T)
    (fun n => (thirds_step T n (thirds_projection T n)).2)
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).const_sub 1).div_const 3
  rw [sub_zero] at hz
  simp_rw [thirds_trace T h] at hl
  have he := tendsto_nhds_unique hl hz
  haveI : Nontrivial R := ⟨⟨0,1,fun heq => by
    have hu := h.unit
    rw [← heq,map_zero] at hu
    norm_num at hu⟩⟩
  exact ⟨p,hp,he,fun _ hq => third_distance T τ h.unit h.cyclic hp he hq⟩

end EMG.Cylinder
