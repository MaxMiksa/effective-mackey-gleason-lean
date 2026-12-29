import EffectiveMackeyGleason.Flip

noncomputable section
namespace EMG.Operator
open Finset
variable {M : Type*} [CStarAlgebra M] {e f x y p q : M}

variable {F : sa M → ℝ} {μ : M → ℝ} {u : ℝ} {n : ℕ} {r : ℕ → M}

def side (F : sa M → ℝ) (x : M) := F (crossPart x)

theorem side_homog (h : Homog F) : Homog (side F) := by
  intro t x
  rw [side,side,cross_smul,h]

def RowBound (F : sa M → ℝ) (u : ℝ) (e : M) : Prop :=
  ∀ x y : M, e*x = x → e*y = y → x*e = 0 → y*e = 0 →
    ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |defect (side F) x y| ≤ 256*u

structure RowCuts (e : M) (n : ℕ) (r : ℕ → M) : Prop where
  count : n ≤ 32
  proj : ∀ i < n, Projection (r i)
  ortho : ∀ i < n, ∀ j < n, i ≠ j → r i * r j = 0
  total : ∑ i ∈ range n, r i = e

def headCut (r : ℕ → M) (j : ℕ) := ∑ i ∈ range j, r i

theorem RowCuts.next {i : ℕ} (w : RowCuts e n r) (hi : i < n) :
    r i * headCut r i = 0 := by
  rw [headCut,mul_sum]
  exact sum_eq_zero fun j hj => w.ortho i hi j ((mem_range.mp hj).trans hi)
    (mem_range.mp hj).ne'

theorem RowCuts.inside {i : ℕ} (w : RowCuts e n r) (hi : i < n) : r i * e = r i := by
  rw [← w.total,mul_sum,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · exact (w.proj i hi).2
  · exact fun j hj h => w.ortho i hi j (mem_range.mp hj) h.symm

theorem add_cut (he : Projection e) (hf : Projection f) (h : e*f = 0) :
    Projection (e+f) := by
  refine ⟨he.1.add hf.1,?_⟩
  rw [add_mul,mul_add,mul_add,he.2,h,reverse_zero he hf h,hf.2,zero_add,add_zero]

theorem RowCuts.head (w : RowCuts e n r) {i : ℕ} (hi : i ≤ n) :
    Projection (headCut r i) := by
  induction i with
  | zero => simp only [headCut,range_zero,sum_empty]; exact ⟨IsSelfAdjoint.zero _,zero_mul _⟩
  | succ i ih =>
    rw [headCut,sum_range_succ,add_comm]
    exact add_cut (w.proj i hi) (ih (by omega)) (w.next hi)

def walk (w : RowCuts e n r) (p : M) (i : ℕ) :=
  if h : i ≤ n then turn (w.head h) p else p

theorem walk_zero (w : RowCuts e n r) (p : M) : walk w p 0 = p := by
  simp [walk,turn_apply,mirror,headCut]

theorem walk_end (w : RowCuts e n r) (he : Projection e) (p : M) :
    walk w p n = turn he p := by
  simp [walk,turn_apply,headCut,w.total]

theorem walk_proj (w : RowCuts e n r) (hp : Projection p) (i : ℕ) :
    Projection (walk w p i) := by
  unfold walk
  split
  · exact turn_proj _ hp
  · exact hp

theorem mirror_add (h : e*f = 0) : mirror e * mirror f = mirror (f+e) := by
  simp only [mirror,sub_mul,mul_sub,one_mul,mul_one,h]
  abel

theorem walk_step (w : RowCuts e n r) (p : M) {i : ℕ} (hi : i < n) :
    walk w p (i+1) = turn (w.proj i hi) (walk w p i) := by
  have h := w.next hi
  have k := reverse_zero (w.proj i hi) (w.head hi.le) h
  rw [walk,dif_pos (show i+1 ≤ n from hi),walk,dif_pos hi.le,turn_apply,turn_apply,turn_apply,
    ← mul_assoc,← mul_assoc,mirror_add h,mul_assoc _ (mirror _) _,mirror_add k,
    add_comm (r i)]
  simp only [headCut,sum_range_succ]

theorem walk_row (w : RowCuts e n r) (hf : Projection f) (ef : e*f = 0)
    (b : x*f = x) (d : p-q = x+star x) {i : ℕ} (hi : i < n) :
    r i * walk w p i * (1-r i) - r i * walk w q i * (1-r i) = r i * x := by
  have z (j : ℕ) (hj : j < n) : r j * f = 0 := by
    rw [← w.inside hj,mul_assoc,ef,mul_zero]
  have t (j : ℕ) (hj : j < n) : x * r j = 0 := by
    rw [← b,mul_assoc,reverse_zero (w.proj j hj) hf (z j hj),mul_zero]
  have l : r i * star x = 0 := by
    have m := congrArg star (t i hi)
    rwa [star_mul,(w.proj i hi).1,star_zero] at m
  have s : x * headCut r i = 0 := by
    rw [headCut,mul_sum]
    exact sum_eq_zero fun j hj => t j ((mem_range.mp hj).trans hi)
  have v : r i * mirror (headCut r i) = r i := by
    rw [mirror,mul_sub,mul_sub,mul_one,w.next hi,sub_zero,sub_zero]
  have k : x * mirror (headCut r i) = x := by
    rw [mirror,mul_sub,mul_sub,mul_one,s,sub_zero,sub_zero]
  rw [← sub_mul,← mul_sub,walk,walk,dif_pos hi.le,dif_pos hi.le,← map_sub,d,turn_apply,
    ← mul_assoc,← mul_assoc,v,mul_add,l,add_zero,mul_assoc (r i) x,k,mul_assoc,mul_sub,mul_one,t i hi,sub_zero]

theorem two_rows (hu : 0 ≤ u) (h : Homog F) (fit : ReflectionFit μ F u)
    (he : Projection e) (hp : Projection p) (hq : Projection q) (row : RowBound F u e) :
    |(μ p-μ q)/2 - (μ (turn he p)-μ (turn he q))/2 -
      side F (e*p*(1-e)-e*q*(1-e))| ≤ (6+512)*u := by
  have unit (z : M) (hz : Projection z) : ‖e*z*(1-e)‖ ≤ 1 :=
    (norm_cut (cut_compl he) _).trans ((cut_norm he _).trans (projection_unit hz))
  have left (z : M) : e*(e*z*(1-e)) = e*z*(1-e) := by rw [← mul_assoc,← mul_assoc,he.2]
  have right (z : M) : e*z*(1-e)*e = 0 := by rw [mul_assoc,sub_mul,one_mul,he.2,sub_self,mul_zero]
  have r := row _ (-(e*q*(1-e))) (left p) (by rw [mul_neg,left]) (right p)
    (by rw [neg_mul,right,neg_zero]) (unit p hp) (by rw [norm_neg]; exact unit q hq)
  rw [defect,← sub_eq_add_neg,homog_neg (side_homog h)] at r
  have i := reflection_cost fit he hp
  have j := reflection_cost fit he hq
  simp only [abs_le,side] at r i j ⊢
  constructor <;> linarith

theorem row_telescope (hu : 0 ≤ u) (h : Homog F) (fit : ReflectionFit μ F u)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0)
    (w : RowCuts e n r) (rows : ∀ i < n, RowBound F u (r i))
    (a : e*x = x) (b : x*f = x) (c : ‖x‖ ≤ 1) :
    |side F x - ∑ i ∈ range n, side F (r i*x)| ≤ 2^15*u := by
  obtain ⟨p,hp,k,d⟩ := mirror_cross_projection he hf ef a b c
  let q := turn hf p
  have hq : Projection q := turn_proj hf hp
  apply telescope w.count (f:=fun i => (μ (walk w p i)-μ (walk w q i))/2) hu
  · intro i hi
    rw [walk_step w p hi,walk_step w q hi,← walk_row w hf ef b d hi]
    exact two_rows hu h fit (w.proj i hi) (walk_proj w hp i) (walk_proj w hq i) (rows i hi)
  · have t : turn he q = p := by unfold q; rw [← k,turn_twice]
    rw [walk_zero,walk_zero,walk_end w he,walk_end w he,t,k]
    have z := cross_difference he hp
    rw [k,d] at z
    have v : crossPart x = (2:ℝ) • crossPart (e*p*(1-e)) := Subtype.ext z
    have l := reflection_cost fit he hp
    rw [k,abs_le] at l
    unfold q side
    rw [v,h,abs_le]
    constructor <;> linarith

def tile (F : sa M → ℝ) (e f z : M) := side F (e*z*f)

theorem tile_homog (h : Homog F) (e f : M) : Homog (tile F e f) := by
  intro t x
  rw [tile,tile,mul_smul_comm,smul_mul_assoc,side_homog h]

theorem tile_unit (he : Projection e) (hf : Projection f) (hx : ‖x‖ ≤ 1) :
    ‖e*x*f‖ ≤ 1 := (norm_cut hf _).trans ((cut_norm he x).trans hx)

theorem row_tile (he : Projection e) (hf : Projection f) (ef : e*f = 0)
    (row : RowBound F u e) : OnBall (tile F e f) (256*u) := by
  intro x y hx hy
  have l (z : M) : e*(e*z*f) = e*z*f := by rw [← mul_assoc,← mul_assoc,he.2]
  have r (z : M) : e*z*f*e = 0 := by rw [mul_assoc,reverse_zero he hf ef,mul_zero]
  unfold defect tile
  rw [mul_add,add_mul]
  exact row _ _ (l x) (l y) (r x) (r y) (tile_unit he hf hx) (tile_unit he hf hy)

theorem finite_tile (hu : 0 ≤ u) (h : Homog F) (fit : ReflectionFit μ F u)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0)
    (w : RowCuts e n r) (rows : ∀ i < n, RowBound F u (r i)) :
    MaxBound (tile F e f) (2^20*u) := by
  apply rescale (tile_homog h e f)
  apply rectangle (fun i : Fin n => tile F (r i) f) hu w.count
  · apply ball_growth
    · intro t z
      simp only [tile_homog h _ _ t,mul_sub,mul_sum]
    · intro z hz
      have l (i : Fin n) : r i * (e*z*f) = r i*z*f := by
        rw [← mul_assoc,← mul_assoc,w.inside i.isLt]
      have d := row_telescope hu h fit he hf ef w rows
        (x:=e*z*f) (by rw [← mul_assoc,← mul_assoc,he.2])
        (by rw [mul_assoc,hf.2]) (tile_unit he hf hz)
      rw [← Fin.sum_univ_eq_sum_range] at d
      simpa only [l,tile] using d
  · intro i
    exact row_tile (w.proj i i.isLt) hf (by rw [← w.inside i.isLt,mul_assoc,ef,mul_zero])
      (rows i i.isLt)

theorem tile_restrict {T : ℝ} (bound : MaxBound (tile F e f) T)
    (a : e*x = x) (b : x*f = x) (c : e*y = y) (d : y*f = y) :
    |defect (side F) x y| ≤ T * max ‖x‖ ‖y‖ := by
  simpa only [tile,defect,mul_add,add_mul,a,b,c,d] using bound x y

theorem cross_norm (he : Projection e) (a : e*x = x) (b : x*e = 0) :
    ‖crossPart x‖ = ‖x‖ := by
  apply le_antisymm
  · by_cases hx : x = 0
    · simp [hx,crossPart,Submodule.norm_coe]
    have hp := norm_pos_iff.mpr hx
    have i : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
    have j := cross_unit (x:=‖x‖⁻¹ • x)
      (by rw [smul_mul_assoc,mul_smul_comm,cross_zero a b,smul_zero,smul_zero]) i
    rwa [cross_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_le_iff₀ hp,mul_one] at j
  · have i := congrArg star b
    rw [star_mul,he.1,star_zero] at i
    change ‖x‖ ≤ ‖x+star x‖
    simpa only [mul_add,a,i,add_zero] using cut_norm he (x+star x)

theorem reflection_of_linear
    (fit : ∀ e p : M, ∀ he : Projection e, ∀ hp : Projection p,
      ∃ φ : sa M →ₗ[ℝ] ℝ, |μ p - φ ⟨p,hp.1⟩| ≤ u ∧
        |μ (turn he p) - φ ⟨turn he p,(turn_proj he hp).1⟩| ≤ u ∧
        |F (crossPart (e*p*(1-e))) - φ (crossPart (e*p*(1-e)))| ≤ 2*u) :
    ReflectionFit μ F u := by
  intro e p he hp
  obtain ⟨φ,a,b,c⟩ := fit e p he hp
  refine ⟨_,_,a,b,?_⟩
  have eq : (⟨p,hp.1⟩ : sa M) - ⟨turn he p,(turn_proj he hp).1⟩ =
      (2:ℝ) • crossPart (e*p*(1-e)) := Subtype.ext (cross_difference he hp)
  rw [← map_sub,eq,map_smul,smul_eq_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact c

end EMG.Operator
