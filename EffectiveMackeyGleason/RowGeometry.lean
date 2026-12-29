import EffectiveMackeyGleason.ReflectionPair
import EffectiveMackeyGleason.MatrixTrace

noncomputable section
namespace EMG.Operator
open Finset
variable {M : Type*} [CStarAlgebra M] {e f x y p q : M}

structure FactorMeasure (M : Type*) [CStarAlgebra M] where
  tr : M →+ ℝ
  cycle : ∀ a b, tr (a*b) = tr (b*a)
  positive : ∀ p, Projection p → 0 ≤ tr p
  compare : ∀ p q, Projection p → Projection q → tr p ≤ tr q → BelowCopy p q

variable (τ : FactorMeasure M) {a b v : M} {n : ℕ} {r : ℕ → M}

theorem copy_source (hp : Projection p) (i : star v*v = p) : v*p = v := by
  have z : star (v*p-v)*(v*p-v) = 0 := by
    rw [star_sub,star_mul,hp.1,sub_mul,mul_sub,mul_sub,← mul_assoc _ v p,
      mul_assoc p (star v),i,hp.2,hp.2,← mul_assoc,i,hp.2,sub_self]
  have t := CStarRing.norm_star_mul_self (x:=v*p-v)
  rw [z,norm_zero] at t
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem copy_range (hp : Projection p) (i : star v*v = p) : Projection (v*star v) := by
  refine ⟨IsSelfAdjoint.mul_star_self _,?_⟩
  rw [← mul_assoc,mul_assoc v (star v),i,copy_source hp i]

theorem below_reverse (he : Projection e) (hp : Projection p) (h : e*p = p) : p*e = p := by
  have k := congrArg star h
  rwa [star_mul,hp.1,he.1] at k

theorem cut_remainder (he : Projection e) (hp : Projection p) (h : e*p = p) :
    Projection (e-p) ∧ p*(e-p) = 0 := by
  have k := below_reverse he hp h
  exact ⟨⟨he.1.sub hp.1,by rw [sub_mul,mul_sub,mul_sub,he.2,h,k,hp.2,sub_self,sub_zero]⟩,
    by rw [mul_sub,k,hp.2,sub_self]⟩

theorem FactorMeasure.upper (he : Projection e) : τ.tr e ≤ τ.tr 1 := by
  have h := τ.positive _ (cut_compl he)
  rwa [map_sub,sub_nonneg] at h

theorem FactorMeasure.copy_le (hp : Projection p) (he : Projection e) (h : BelowCopy p e) :
    τ.tr p ≤ τ.tr e := by
  obtain ⟨v,i,j⟩ := h
  have k := τ.positive _ (cut_remainder he (copy_range hp i)
    (by rw [← mul_assoc,j])).1
  rwa [map_sub,τ.cycle v,i,sub_nonneg] at k

theorem FactorMeasure.place (hp : Projection p) (he : Projection e) (h : τ.tr p ≤ τ.tr e) :
    ∃ a, Projection a ∧ e*a = a ∧ τ.tr a = τ.tr p := by
  obtain ⟨v,i,j⟩ := τ.compare _ _ hp he h
  exact ⟨_,copy_range hp i,by rw [← mul_assoc,j],by rw [τ.cycle v,i]⟩

theorem FactorMeasure.rank_piece (hp : Projection p) (unit : τ.tr p = 1)
    (he : Projection e) (size : (n:ℝ) ≤ τ.tr e) :
    ∃ a, Projection a ∧ e*a = a ∧ τ.tr a = n := by
  induction n generalizing e with
  | zero => exact ⟨0,⟨IsSelfAdjoint.zero _,zero_mul _⟩,mul_zero _,by simp⟩
  | succ n ih =>
    push_cast at size
    obtain ⟨a,ha,l,t⟩ := τ.place hp he (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
    obtain ⟨b,hb,r,s⟩ := ih (cut_remainder he ha l).1 (by rw [map_sub]; linarith)
    have ab : a*b = 0 := by rw [← r,← mul_assoc,(cut_remainder he ha l).2,zero_mul]
    rw [sub_mul,ab,sub_zero] at r
    exact ⟨_,add_cut ha hb ab,by rw [mul_add,l,r],by rw [map_add,s,t,unit]; push_cast; ring⟩

theorem RowCuts.append (w : RowCuts e n r) (lt : n < 32) (hp : Projection p)
    (h : e*p = 0) :
    RowCuts (e+p) (n+1) (fun i => if i = n then p else r i) := by
  have k (i : ℕ) (hi : i < n) : r i * p = 0 := by
    rw [← w.inside hi,mul_assoc,h,mul_zero]
  refine ⟨lt,?_,?_,?_⟩
  · intro i hi
    split
    · exact hp
    · exact w.proj i (by omega)
  · intro i hi j hj ne
    split <;> split
    · omega
    · exact reverse_zero (w.proj j (by omega)) hp (k j (by omega))
    · exact k i (by omega)
    · exact w.ortho i (by omega) j (by omega) ne
  · rw [sum_range_succ,if_pos rfl,← w.total]
    congr 1
    exact sum_congr rfl fun i hi => if_neg (mem_range.mp hi).ne

theorem FactorMeasure.partition (hp : Projection p) (he : Projection e)
    (cap : n+1 ≤ 32) (size : τ.tr e ≤ ((n:ℝ)+1)*τ.tr p) :
    ∃ r, RowCuts e (n+1) r ∧ ∀ i < n+1, τ.tr (r i) ≤ τ.tr p := by
  induction n generalizing e with
  | zero =>
    refine ⟨fun _ => e,⟨cap,fun _ _ => he,?_,by simp⟩,fun _ _ => ?_⟩
    · intro i hi j hj ne; omega
    · simpa using size
  | succ n ih =>
    push_cast at size
    have pick : ∃ a, Projection a ∧ e*a = a ∧ τ.tr a ≤ τ.tr p ∧
        τ.tr (e-a) ≤ ((n:ℝ)+1)*τ.tr p := by
      rcases le_total (τ.tr p) (τ.tr e) with h|h
      · obtain ⟨a,ha,l,t⟩ := τ.place hp he h
        exact ⟨a,ha,l,t.le,by rw [map_sub,t]; linarith⟩
      · refine ⟨e,he,he.2,h,?_⟩
        rw [sub_self,map_zero]
        exact mul_nonneg (by positivity) (τ.positive _ hp)
    obtain ⟨a,ha,l,t,s⟩ := pick
    obtain ⟨k,z⟩ := cut_remainder he ha l
    obtain ⟨r,w,b⟩ := ih k (by omega) s
    have y := w.append (by omega) ha (reverse_zero ha k z)
    rw [sub_add_cancel] at y
    refine ⟨_,y,fun i hi => ?_⟩
    split
    · exact t
    · exact b i (by omega)

theorem FactorMeasure.ninths (hp : Projection p) (ninth : 9*τ.tr p = τ.tr 1)
    (he : Projection e) :
    ∃ r, RowCuts e 9 r ∧ ∀ i < 9, 9*τ.tr (r i) ≤ τ.tr 1 := by
  obtain ⟨r,w,b⟩ := τ.partition (n:=8) hp he (by decide)
    (by norm_num; linarith [τ.upper he])
  exact ⟨r,w,fun i hi => by linarith [b i hi]⟩

theorem FactorMeasure.large_rows {d : ℕ} (hd : 9 ≤ d) (dim : τ.tr 1 = d)
    (hp : Projection p) (unit : τ.tr p = 1) (he : Projection e) :
    ∃ r, RowCuts e 17 r ∧ ∀ i < 17, τ.tr (r i) ≤ ↑(d/9 : ℕ) := by
  have lo : (↑(d/9 : ℕ) : ℝ) ≤ d := by exact_mod_cast (show d/9 ≤ d by omega)
  have hi : (d:ℝ) ≤ 17*↑(d/9 : ℕ) := by exact_mod_cast (show d ≤ 17*(d/9) by omega)
  obtain ⟨a,ha,_,h⟩ := τ.rank_piece hp unit (e:=1) ⟨IsSelfAdjoint.one _,one_mul _⟩
    (lo.trans_eq dim.symm)
  obtain ⟨r,w,b⟩ := τ.partition (n:=16) ha he (by decide)
    (by rw [h]; norm_num; linarith [τ.upper he])
  exact ⟨r,w,fun i hi => (b i hi).trans_eq h⟩

theorem FactorMeasure.small_rows (dim : τ.tr 1 ≤ 8)
    (hp : Projection p) (unit : τ.tr p = 1) (he : Projection e) :
    ∃ r, RowCuts e 8 r ∧ ∀ i < 8, τ.tr (r i) ≤ 1 := by
  obtain ⟨r,w,b⟩ := τ.partition (n:=7) hp he (by decide)
    (by rw [unit]; norm_num; linarith [τ.upper he])
  exact ⟨r,w,fun i hi => (b i hi).trans_eq unit⟩

theorem FactorMeasure.joint_size (he : Projection e) (w : JointCut e p q) :
    Projection (e+(p+q)) ∧ τ.tr (e+(p+q)) ≤ 3*τ.tr e := by
  refine ⟨add_cut he (add_cut w.first w.second w.pq) (by rw [mul_add,w.ep,w.eq,add_zero]),?_⟩
  rw [map_add,map_add]
  linarith [τ.copy_le w.first he w.smallFirst,τ.copy_le w.second he w.smallSecond]

theorem FactorMeasure.triple (he : Projection e) (small : 3*τ.tr e ≤ τ.tr 1) :
    ∃ a b, star a*a = e ∧ star b*b = e ∧ e*a = 0 ∧ e*b = 0 ∧ star a*b = 0 := by
  obtain ⟨a,i,j⟩ := τ.compare e (1-e) he (cut_compl he) (by
    rw [map_sub]; linarith [τ.positive e he])
  rw [sub_mul,one_mul,sub_eq_self] at j
  have k := copy_range he i
  have l : e*(a*star a) = 0 := by rw [← mul_assoc,j,zero_mul]
  obtain ⟨b,s,t⟩ := τ.compare e (1-(e+a*star a)) he (cut_compl (add_cut he k l))
    (by rw [map_sub,map_add,τ.cycle a,i]; linarith)
  have eb : e*b = 0 := by
    rw [← t,← mul_assoc,mul_sub,mul_one,mul_add,he.2,l,add_zero,sub_self,zero_mul]
  have z := congrArg star j
  rw [star_mul,he.1,star_zero] at z
  refine ⟨a,b,i,s,j,eb,?_⟩
  rw [← t,← mul_assoc,mul_sub,mul_one,mul_add,z,← mul_assoc,i,
    show e*star a = star a by
      have d := congrArg star (copy_source he i)
      rwa [star_mul,he.1] at d,zero_add,sub_self,zero_mul]

def IntegralRanks : Prop := ∀ p, Projection p → ∃ k : ℕ, τ.tr p = k

theorem FactorMeasure.enlarge_three (ranks : IntegralRanks τ) (dim : 3 ≤ τ.tr 1)
    (hp : Projection p) (unit : τ.tr p = 1) (he : Projection e) (size : τ.tr e ≤ 3) :
    ∃ a, Projection a ∧ a*e = e ∧ τ.tr a = 3 := by
  obtain ⟨k,hk⟩ := ranks e he
  have lk : k ≤ 3 := by exact_mod_cast (show (k:ℝ) ≤ 3 by linarith)
  have dk : ((3-k:ℕ):ℝ) = 3 - τ.tr e := by rw [Nat.cast_sub lk, hk]; norm_num
  obtain ⟨a,ha,l,t⟩ := τ.rank_piece (n:=3-k) hp unit (cut_compl he)
    (by rw [map_sub,dk]; linarith)
  rw [sub_mul,one_mul,sub_eq_self] at l
  exact ⟨_,add_cut he ha l,by rw [add_mul,he.2,reverse_zero he ha l,add_zero],
    by rw [map_add,t,dk]; ring⟩

variable {F : sa M → ℝ} {u : ℝ}

def ThreeFit (F : sa M → ℝ) (u : ℝ) : Prop :=
  ∀ a, Projection a → τ.tr a = 3 → ∃ φ : sa M →ₗ[ℝ] ℝ,
    ∀ z : sa M, a*z.val = z.val → |F z - φ z| ≤ 2*u*‖z‖

theorem FactorMeasure.small_local (hu : 0 ≤ u) (ranks : IntegralRanks τ) (dim : 3 ≤ τ.tr 1)
    (hp : Projection p) (unit : τ.tr p = 1) (fit : ThreeFit τ F u) (size : τ.tr e ≤ 1) :
    LocalCorners F u e := by
  intro i j w he z y l r hz hy
  right
  obtain ⟨k,t⟩ := τ.joint_size he w
  obtain ⟨a,ha,s,b⟩ := τ.enlarge_three ranks dim hp unit k (by linarith)
  obtain ⟨φ,h⟩ := fit a ha b
  have az : a*z.val = z.val := by rw [← l,← mul_assoc,s]
  have ay : a*y.val = y.val := by rw [← r,← mul_assoc,s]
  have aa : a*(z+y).val = (z+y).val := by
    change a*(z.val+y.val) = z.val+y.val
    rw [mul_add,az,ay]
  have bound (x : sa M) (hx : a*x.val = x.val) (v : ℝ) (h' : ‖x‖ ≤ v) :=
    (h x hx).trans (mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*u by positivity))
  have m := bound z az 1 hz
  have n := bound y ay 1 hy
  have o := bound _ aa _ ((norm_add_le _ _).trans (add_le_add hz hy))
  rw [map_add] at o
  simp only [defect,abs_le] at m n o ⊢
  constructor <;> linarith

open Constants

theorem turn_inside (he : Projection e) (hp : Projection p) (le : p*e = e) :
    turn he p = p := by
  apply turn_fixed
  rw [mirror,sub_mul,sub_mul,one_mul,below_reverse hp he le,mul_sub,mul_sub,mul_one,le]

theorem turn_unit (he : Projection e) (z : sa M) (hz : ‖z‖ ≤ 1) : ‖reflectSA he z‖ ≤ 1 := by
  have l := CStarRing.norm_star_mul_self (x:=mirror e)
  rw [mirror_self he,mirror_sq he] at l
  have k : ‖(1:M)‖ ≤ 1 := projection_unit ⟨IsSelfAdjoint.one _,one_mul _⟩
  have m : ‖mirror e‖ ≤ 1 := by nlinarith
  change ‖mirror e*z.val*mirror e‖ ≤ 1
  exact (norm_mul_le _ _).trans (mul_le_one₀
    ((norm_mul_le _ _).trans (mul_le_one₀ m (norm_nonneg _) hz)) (norm_nonneg _) m)

theorem turn_outside (he : Projection e) (hp : Projection p) (le : p*e = e)
    (hq : Projection q) :
    cornerMap (cut_compl hp) (asSA (turn_proj he hq)) =
      cornerMap (cut_compl hp) (asSA hq) := by
  have a : (1-p)*mirror e = 1-p := by
    rw [mirror,mul_sub,mul_sub,mul_one,sub_mul,one_mul,le,sub_self,sub_zero,sub_zero]
  have b : mirror e*(1-p) = 1-p := by
    have t := congrArg star a
    rwa [star_mul,mirror_self he,(cut_compl hp).1] at t
  apply Subtype.ext
  change (1-p)*(mirror e*q*mirror e)*(1-p) = (1-p)*q*(1-p)
  rw [← mul_assoc,← mul_assoc,a,mul_assoc _ (mirror e),b]

theorem turn_shift (he : Projection e) (hp : Projection p) (le : p*e = e)
    (z : sa M) (hq : Projection q) (k : p*q*p = (shifted hp z).val) :
    cornerMap hp (asSA (turn_proj he hq)) = shifted hp (reflectSA he z) := by
  have a := congrArg (turn he) k
  change turn he (p*q*p) = turn he ((1/4:ℝ) • (p+z.val)) at a
  rw [map_mul,map_mul,map_smul,map_add,turn_inside he hp le] at a
  exact Subtype.ext a

variable {w : Model M} {μ : sa M → ℝ} {B ε G : ℝ}

theorem pair_centered (fit : PairFits w.spectral μ B ε G)
    (he : Projection e) (hp : Projection p) (z : sa M) (m : ℝ) (hm : 0 ≤ m)
    (hz : ‖z‖ ≤ m) (eq : cornerMap he (asSA hp) = (1/4:ℝ) • (m • asSA he + z)) :
    |lift w.spectral μ (cornerMap he (asSA hp)) -
      (m * lift w.spectral μ (asSA he) + lift w.spectral μ z)/4| ≤ 2*(D G*ε)*m := by
  obtain ⟨W,A,⟨ρ,mem⟩,_,⟨p₀,h₀,_⟩,_,φ,hφ,_,near⟩ :=
    fit (asSA he) (asSA hp) ((w.proj _).mpr he) ((w.proj _).mpr hp)
  have a : asSA he ∈ W := (mem _).mpr (fun _ i _ => i)
  have b : cornerMap he (asSA hp) ∈ W := by
    apply (mem _).mpr
    intro U i j
    change Commute U (ρ.action (e*p*e))
    simp only [map_mul]
    exact (i.mul_right j).mul_right i
  have c : z ∈ W := by
    have h : z = (4:ℝ) • cornerMap he (asSA hp) - m • asSA he := by
      rw [eq,smul_smul,show (4:ℝ)*(1/4) = 1 by norm_num,one_smul,add_sub_cancel_left]
    rw [h]
    exact W.sub_mem (W.smul_mem _ b) (W.smul_mem _ a)
  obtain ⟨ψ,ext,_⟩ := Real.exists_extension_norm_eq W φ
  have nonneg := (abs_nonneg _).trans (hφ p₀ h₀)
  have bound (y : sa M) (hy : y ∈ W) (v : ℝ) (l : ‖y‖ ≤ v) :
      |lift w.spectral μ y - ψ y| ≤ 2*(D G*ε)*v := by
    have k := near ⟨y,hy⟩
    rw [← ext] at k
    exact k.trans (mul_le_mul_of_nonneg_left l (by positivity))
  have ne : ‖asSA he‖ ≤ 1 := projection_unit he
  have i := mul_le_mul_of_nonneg_left (bound _ a 1 ne) hm
  rw [← abs_of_nonneg hm,← abs_mul,abs_of_nonneg hm] at i
  have j := bound _ c m hz
  have k := bound _ b (m/2) (by
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have l := norm_add_le (m • asSA he) z
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm] at l
    linarith [mul_le_of_le_one_right hm ne])
  rw [eq,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at k
  rw [eq]
  simp only [abs_le] at i j k ⊢
  constructor <;> linarith

theorem centered_cost (d : Data w.spectral μ B ε) (fit : PairFits w.spectral μ B ε G)
    (hg : 0 ≤ G) (he : Projection e) (hp : Projection p) (hq : Projection q) (o : p*q = 0)
    (z t : sa M) (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (l : cornerMap he (asSA hp) = shifted he z) (r : cornerMap he (asSA hq) = shifted he t) :
    |defect (lift w.spectral μ) (shifted he z) (shifted he t) -
      defect (lift w.spectral μ) z t / 4| ≤ 8*(c G*ε) := by
  have a := pair_centered fit he hp z 1 (by norm_num) hz (by rw [one_smul]; exact l)
  have b := pair_centered fit he hq t 1 (by norm_num) ht (by rw [one_smul]; exact r)
  have k := pair_centered fit he (add_cut hp hq o) (z+t) 2 (by norm_num)
    (by linarith [norm_add_le z t]) (by
      rw [show asSA (add_cut hp hq o) = asSA hp + asSA hq from rfl,map_add,l,r,
        two_smul,add_add_add_comm,smul_add]; rfl)
  rw [show asSA (add_cut hp hq o) = asSA hp + asSA hq from rfl,map_add,l,r] at k
  rw [l] at a
  rw [r] at b
  have le := mul_le_mul_of_nonneg_right (show D G ≤ c G by unfold c K; linarith [boot_pos hg])
    d.error_nonneg
  simp only [defect,abs_le] at a b k ⊢
  constructor <;> linarith

theorem FactorMeasure.compare_shift (d : Data w.spectral μ B ε)
    (fit : PairFits w.spectral μ B ε G) (hg : 0 ≤ G)
    (he : Projection e) (hp : Projection p) (le : p*e = e) (size : 3*τ.tr p ≤ τ.tr 1)
    (z t : sa M) (l : p*z.val = z.val) (r : p*t.val = t.val) (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    Compared (defect (lift w.spectral μ) z t)
      (defect (lift w.spectral μ) (reflectSA he z) (reflectSA he t)) (c G*ε) := by
  obtain ⟨v,s,i,j,a',b',o⟩ := τ.triple hp size
  obtain ⟨a,b,ha,hb,ab,A,B'⟩ := orthogonal_lifts hp z t l r hz ht i j a' b' o
  have left := pair_corner_test d fit hp ha hb ab
  have right := pair_corner_test d fit hp (turn_proj he ha) (turn_proj he hb)
    (by rw [← map_mul,ab,map_zero])
  rw [turn_outside he hp le ha,turn_outside he hp le hb,turn_shift he hp le z ha A,
    turn_shift he hp le t hb B'] at right
  rw [show cornerMap hp (asSA ha) = shifted hp z from Subtype.ext A,
      show cornerMap hp (asSA hb) = shifted hp t from Subtype.ext B'] at left
  exact ⟨_,_,_,left,right,centered_cost d fit hg hp ha hb ab z t hz ht (Subtype.ext A)
    (Subtype.ext B'),centered_cost d fit hg hp (turn_proj he ha) (turn_proj he hb)
      (by rw [← map_mul,ab,map_zero]) _ _ (turn_unit he z hz) (turn_unit he t ht)
      (turn_shift he hp le z ha A) (turn_shift he hp le t hb B')⟩

theorem FactorMeasure.large_local (d : Data w.spectral μ B ε)
    (fit : PairFits w.spectral μ B ε G) (hg : 0 ≤ G)
    (size : 9*τ.tr e ≤ τ.tr 1) :
    LocalCorners (lift w.spectral μ) (c G*ε) e := by
  intro a b s he z t l r hz ht
  obtain ⟨hp,h⟩ := τ.joint_size he s
  have k : (e+(a+b))*e = e := by
    rw [add_mul,add_mul,he.2,reverse_zero he s.first s.ep,reverse_zero he s.second s.eq,
      add_zero,add_zero]
  exact Or.inl (τ.compare_shift d fit hg he hp k (by linarith) z t l r hz ht)

theorem finite_real_values [FiniteDimensional ℝ M] [Nontrivial M] (x : M) :
    (spectrum ℝ x).Finite := by
  apply (Polynomial.finite_setOf_isRoot (minpoly.ne_zero (IsIntegral.of_finite ℝ x))).subset
  intro t ht
  have k := spectrum.subset_polynomial_aeval x (minpoly ℝ x)
    (show Polynomial.eval t (minpoly ℝ x) ∈ (fun r => Polynomial.eval r (minpoly ℝ x)) ''
        spectrum ℝ x from ⟨t,ht,rfl⟩)
  rw [minpoly.aeval,spectrum.zero_eq] at k
  exact k

theorem inverse_root_support (x : M) (fin : (spectrum ℝ (star x*x)).Finite) :
    ∃ g : M, IsSelfAdjoint g ∧ g*(star x*x) = star x*x*g ∧
      (star x*x)*(g*(star x*x)*g) = star x*x := by
  let y := star x*x
  have hy : IsSelfAdjoint y := IsSelfAdjoint.star_mul_self _
  let f := fun t : ℝ => (Real.sqrt t)⁻¹
  have k := (cfc_commute_cfc f (fun t : ℝ => t) y).eq
  rw [cfc_id' ℝ y hy] at k
  refine ⟨cfc f y,cfc_predicate _ _,k,?_⟩
  change y*(cfc f y*y*cfc f y) = y
  have eq : Set.EqOn (fun t : ℝ => t*(f t*t*f t)) (fun t => t) (spectrum ℝ y) := by
    intro t ht
    by_cases h : t = 0
    · simp [h]
    have l := lt_of_le_of_ne (spectrum_star_mul_self_nonneg t ht) (Ne.symm h)
    have nz := (Real.sqrt_pos.mpr l).ne'
    unfold f
    field_simp
  have s := cfc_congr eq
  rw [cfc_mul (fun t : ℝ => t) (fun t => f t*t*f t) y (fin.continuousOn _) (fin.continuousOn _),
    cfc_mul (fun t => f t*t) f y (fin.continuousOn _) (fin.continuousOn _),
    cfc_mul f (fun t => t) y (fin.continuousOn _) (fin.continuousOn _),cfc_id' ℝ y hy] at s
  exact s

theorem supports_of_finite_spectrum (fin : ∀ x : M, (spectrum ℝ (star x*x)).Finite) :
    RightSupports M := by
  intro e t x _ ht l r
  obtain ⟨g,hg,k,j⟩ := inverse_root_support x (fin x)
  let p := g*(star x*x)*g
  have i : star (x*g)*(x*g) = p := by rw [star_mul,hg,← mul_assoc,mul_assoc g]
  have hp : IsSelfAdjoint p := i ▸ IsSelfAdjoint.star_mul_self _
  have idm : p*p = p := by
    change g*(star x*x)*g*p = _
    rw [show g*(star x*x)*g = g*g*(star x*x) by rw [mul_assoc g g,mul_assoc g (star x*x),k],
      mul_assoc _ (star x*x),j,mul_assoc g g,k,← mul_assoc]
  have s := congrArg star r
  rw [star_mul,ht.1] at s
  have tp : t*p = p := by unfold p; rw [k,← mul_assoc,← mul_assoc,← mul_assoc,s]
  have z : star (x*p-x)*(x*p-x) = 0 := by
    have eq : star x*x*p = star x*x := j
    rw [star_sub,star_mul,hp,sub_mul,mul_sub,mul_sub,← mul_assoc _ x p,
      mul_assoc p (star x),mul_assoc p _ p,eq,← mul_assoc (star x) x p,eq,sub_self,sub_self,sub_zero]
  have h := CStarRing.norm_star_mul_self (x:=x*p-x)
  rw [z,norm_zero] at h
  exact ⟨p,⟨hp,idm⟩,sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith)),tp,
    x*g,i,by rw [← mul_assoc,l]⟩

theorem finite_right_supports [FiniteDimensional ℝ M] [Nontrivial M] : RightSupports M :=
  supports_of_finite_spectrum (fun _ => finite_real_values _)

theorem FactorMeasure.ninth_rectangle (d : Data w.spectral μ B ε)
    (fit : PairFits w.spectral μ B ε G) (hg : 0 ≤ G)
    (rs : RightSupports M) (hp : Projection p) (ninth : 9*τ.tr p = τ.tr 1)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0)
    (l : e*x = x) (s : x*f = x) (k : e*y = y) (t : y*f = y) :
    |defect (side (lift w.spectral μ)) x y| ≤ 2^20*(c G*ε)*max ‖x‖ ‖y‖ := by
  obtain ⟨r,a,b⟩ := τ.ninths hp ninth he
  exact finite_rectangle (mul_nonneg (c_pos hg).le d.error_nonneg) (lift_homog d)
    (reflection_lift fit hg d.error_nonneg) rs he hf ef a
    (fun i hi => τ.large_local d fit hg (b i hi)) l s k t

theorem FactorMeasure.rank_rectangle [FiniteDimensional ℝ M] [Nontrivial M]
    (d : Data w.spectral μ B ε) (fit : PairFits w.spectral μ B ε G) (hg : 0 ≤ G)
    (dim : τ.tr 1 = n) (hd : 3 ≤ n) (hp : Projection p) (unit : τ.tr p = 1)
    (low : n ≤ 8 → IntegralRanks τ ∧ ThreeFit τ (lift w.spectral μ) (c G*ε))
    (he : Projection e) (hf : Projection f) (ef : e*f = 0)
    (l : e*x = x) (s : x*f = x) (k : e*y = y) (t : y*f = y) :
    |defect (side (lift w.spectral μ)) x y| ≤ 2^20*(c G*ε)*max ‖x‖ ‖y‖ := by
  have pos := mul_nonneg (c_pos hg).le d.error_nonneg
  have refl := reflection_lift fit hg d.error_nonneg
  by_cases big : 9 ≤ n
  · obtain ⟨r,a,b⟩ := τ.large_rows big dim hp unit he
    have size : 9*(↑(n/9 : ℕ):ℝ) ≤ n := by exact_mod_cast (show 9*(n/9) ≤ n by omega)
    apply finite_rectangle pos (lift_homog d) refl finite_right_supports he hf ef a _ l s k t
    exact fun i hi => τ.large_local d fit hg (by linarith [b i hi])
  · have sm : n ≤ 8 := by omega
    have hi : τ.tr 1 ≤ 8 := by rw [dim]; exact_mod_cast sm
    have lo : 3 ≤ τ.tr 1 := by rw [dim]; exact_mod_cast hd
    obtain ⟨r,a,b⟩ := τ.small_rows hi hp unit he
    obtain ⟨ranks,three⟩ := low sm
    exact finite_rectangle pos (lift_homog d) refl finite_right_supports he hf ef a
      (fun i hi => τ.small_local pos ranks lo hp unit three (b i hi)) l s k t

theorem join_copy (ha : Projection a) (hq : Projection q) (i : star v*v = a)
    (j : q*v = v) (rest : BelowCopy (p-a) (q-v*star v)) : BelowCopy p q := by
  obtain ⟨z,k,l⟩ := rest
  have s : q*(v*star v) = v*star v := by rw [← mul_assoc,j]
  have t : q*z = z := by rw [← l,← mul_assoc,mul_sub,hq.2,s]
  have u := congrArg star j
  rw [star_mul,hq.1] at u
  have m := congrArg star (copy_source ha i)
  rw [star_mul,ha.1] at m
  have vz : star v*z = 0 := by
    rw [← l,← mul_assoc,mul_sub,u,← mul_assoc,i,m,sub_self,zero_mul]
  have zv := congrArg star vz
  rw [star_mul,star_star,star_zero] at zv
  exact ⟨v+z,by rw [star_add,add_mul,mul_add,mul_add,i,vz,zv,k]; abel,
    by rw [mul_add,j,t]⟩

theorem rank_comparison (tr : M →+ ℝ) (cyc : ∀ a b, tr (a*b) = tr (b*a))
    (integral : ∀ a, Projection a → ∃ k : ℕ, tr a = k)
    (faithful : ∀ a, Projection a → tr a = 0 → a = 0)
    (linking : ∀ a b : M, a ≠ 0 → b ≠ 0 → ∃ z, b*z*a ≠ 0)
    (rs : RightSupports M) (hp : Projection p) (hq : Projection q) (size : tr p ≤ tr q) :
    BelowCopy p q := by
  obtain ⟨n,hn⟩ := integral p hp
  induction n using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    by_cases zero : p = 0
    · exact ⟨0,by rw [zero,mul_zero],mul_zero _⟩
    have nz : q ≠ 0 := by
      intro h
      rw [h,map_zero] at size
      exact zero (faithful p hp (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]))
    obtain ⟨z,hz⟩ := linking p q zero nz
    obtain ⟨a,ha,k,l,v,i,j⟩ := rs q p (q*z*p) hq hp
      (by rw [← mul_assoc,← mul_assoc,hq.2]) (by rw [mul_assoc,hp.2])
    have ta : 0 < tr a := by
      obtain ⟨m,hm⟩ := integral a ha
      have ne : tr a ≠ 0 := by
        intro h
        rw [faithful a ha h,mul_zero] at k
        exact hz k.symm
      exact lt_of_le_of_ne (by rw [hm]; positivity) ne.symm
    have r := (cut_remainder hp ha l).1
    have s := (cut_remainder hq (copy_range ha i) (by rw [← mul_assoc,j])).1
    obtain ⟨m,hm⟩ := integral _ r
    have lt : m < n := by
      rw [map_sub] at hm
      exact_mod_cast (show (m:ℝ) < n by linarith)
    exact join_copy ha hq i j (ih m lt r s
      (by rw [map_sub,map_sub,cyc v,i]; linarith) hm)

open scoped Matrix.L2OpNorm
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

local instance complexMatrixAlgebra : CStarAlgebra (Matrix I I ℂ) where

def rankTrace (I : Type*) [Fintype I] : Matrix I I ℂ →+ ℝ where
  toFun a := a.trace.re
  map_zero' := by simp
  map_add' a b := by simp

omit [Nonempty I] in
theorem matrix_integral (a : Matrix I I ℂ) (ha : Projection a) :
    ∃ k : ℕ, rankTrace I a = k :=
  ⟨a.rank,Compression.projection_trace_rank ha.1 ha.2⟩

omit [Nonempty I] in
theorem matrix_faithful (a : Matrix I I ℂ) (ha : Projection a) (zero : rankTrace I a = 0) :
    a = 0 := by
  change a.trace.re = 0 at zero
  rw [← ha.2,Matrix.trace,Complex.re_sum] at zero
  change (∑ i, ((a*a) i i).re) = 0 at zero
  have h : a.IsHermitian := ha.1
  simp only [Compression.hermitian_square_diag h] at zero
  ext i j
  have row := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg
    (fun _ _ => sq_nonneg _))).mp zero i (mem_univ i)
  have cell := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp row j (mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp cell)

omit [Nonempty I] in
theorem matrix_linking (a b : Matrix I I ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ z, b*z*a ≠ 0 := by
  have nz (c : Matrix I I ℂ) (h : c ≠ 0) : ∃ i j, c i j ≠ 0 := by
    by_contra! k
    exact h (Matrix.ext fun i j => k i j)
  obtain ⟨i,j,h⟩ := nz a ha
  obtain ⟨k,l,g⟩ := nz b hb
  refine ⟨Matrix.stdBasisMatrix l i 1,fun t => ?_⟩
  have eq := congrArg (fun c : Matrix I I ℂ => c k j) t
  change (b*Matrix.stdBasisMatrix l i (1:ℂ)*a : Matrix I I ℂ) k j = 0 at eq
  rw [Matrix.mul_apply,sum_eq_single i] at eq
  · rw [Matrix.StdBasisMatrix.mul_right_apply_same,mul_one] at eq
    exact mul_ne_zero g h eq
  · intro m _ ne
    rw [Matrix.StdBasisMatrix.mul_right_apply_of_ne _ _ _ _ _ ne,zero_mul]
  · simp

def matrixMeasure (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    FactorMeasure (Matrix I I ℂ) where
  tr := rankTrace I
  cycle a b := congrArg Complex.re (Matrix.trace_mul_comm a b)
  positive a ha := by
    obtain ⟨n,h⟩ := matrix_integral a ha
    rw [h]
    positivity
  compare _ _ ha hb h := rank_comparison (rankTrace I)
    (fun a b => congrArg Complex.re (Matrix.trace_mul_comm a b))
    matrix_integral matrix_faithful matrix_linking finite_right_supports ha hb h

theorem matrix_seed (i : I) : ∃ p, Projection p ∧ (matrixMeasure I).tr p = 1 := by
  refine ⟨Matrix.stdBasisMatrix i i 1,⟨?_,?_⟩,?_⟩
  · rw [IsSelfAdjoint,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_stdBasisMatrix,star_one]
  · rw [Matrix.StdBasisMatrix.mul_same,mul_one]
  · change (Matrix.stdBasisMatrix i i (1:ℂ)).trace.re = 1
    rw [Matrix.trace,Matrix.StdBasisMatrix.diag_same]
    simp [Pi.single_apply]

theorem matrix_rectangle {W : Model (Matrix I I ℂ)} {ν : sa (Matrix I I ℂ) → ℝ}
    {E H X Y : Matrix I I ℂ} (d : Data W.spectral ν B ε)
    (fit : PairFits W.spectral ν B ε G) (hg : 0 ≤ G)
    (hd : 3 ≤ Fintype.card I)
    (low : Fintype.card I ≤ 8 → ThreeFit (matrixMeasure I) (lift W.spectral ν) (c G*ε))
    (he : Projection E) (hf : Projection H) (ef : E*H = 0)
    (l : E*X = X) (s : X*H = X) (k : E*Y = Y) (t : Y*H = Y) :
    |defect (side (lift W.spectral ν)) X Y| ≤ 2^20*(c G*ε)*max ‖X‖ ‖Y‖ := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨p,hp,unit⟩ := matrix_seed i
  have dim : (matrixMeasure I).tr 1 = Fintype.card I := by
    change (1 : Matrix I I ℂ).trace.re = _
    simp
  exact (matrixMeasure I).rank_rectangle d fit hg dim hd hp unit
    (fun h => ⟨matrix_integral,low h⟩) he hf ef l s k t

theorem matrix_large_rectangle {W : Model (Matrix I I ℂ)} {ν : sa (Matrix I I ℂ) → ℝ}
    {E H X Y : Matrix I I ℂ} (d : Data W.spectral ν B ε)
    (fit : PairFits W.spectral ν B ε G) (hg : 0 ≤ G)
    (hd : 9 ≤ Fintype.card I)
    (he : Projection E) (hf : Projection H) (ef : E*H = 0)
    (l : E*X = X) (s : X*H = X) (k : E*Y = Y) (t : Y*H = Y) :
    |defect (side (lift W.spectral ν)) X Y| ≤ 2^20*(c G*ε)*max ‖X‖ ‖Y‖ := by
  exact matrix_rectangle d fit hg (by omega) (fun h => by omega) he hf ef l s k t

end EMG.Operator
