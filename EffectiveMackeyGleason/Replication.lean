import EffectiveMackeyGleason.Assembly

noncomputable section
namespace EMG
open Finset
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two reflected averages in the algebra of a single pair. -/
theorem reflection {p r a b o v w s t u : ℝ} (hu : 0 ≤ u)
    (hp : |p-v| ≤ u) (hr : |r-w| ≤ u)
    (ha : |a-s| ≤ u) (hb : |b-t| ≤ u)
    (diagonal : (v+w)/2 = s+t) (off : |o-(v-w)/2| ≤ 2*u) :
    |(p+r)/2-a-b| ≤ 3*u ∧ |(p-r)/2-o| ≤ 3*u ∧ |p-a-b-o| ≤ 6*u := by
  simp only [abs_le] at *
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

def Reflected (p a b o u : ℝ) : Prop :=
  ∃ r v w s t : ℝ, |p-v| ≤ u ∧ |r-w| ≤ u ∧ |a-s| ≤ u ∧ |b-t| ≤ u ∧
    (v+w)/2 = s+t ∧ |o-(v-w)/2| ≤ 2*u

theorem reflected_split {p a b o u : ℝ} (hu : 0 ≤ u) (h : Reflected p a b o u) :
    |p-a-b-o| ≤ 6*u := by
  obtain ⟨_,_,_,_,_,i,j,k,l,d,e⟩ := h
  exact (reflection hu i j k l d e).2.2

theorem auxiliary_corner {x y z a b c u : ℝ}
    (hp : |x-a| ≤ 3*u) (hq : |y-b| ≤ 3*u) (hs : |z-c| ≤ 3*u)
    (ortho : |z-x-y| ≤ u) : |c-a-b| ≤ 10*u := by
  simp only [abs_le] at *
  constructor <;> linarith

/-- The first three entries are the reflected averages for the two
columns and their sum. The last three are the sums of the two compressions. -/
def CornerTest (d common u : ℝ) : Prop :=
  ∃ x y z a b c : ℝ, |x-a| ≤ 3*u ∧ |y-b| ≤ 3*u ∧ |z-c| ≤ 3*u ∧
    |z-x-y| ≤ u ∧ c-a-b = d+common

theorem corner_bound {d common u : ℝ} (h : CornerTest d common u) : |d+common| ≤ 10*u := by
  obtain ⟨_,_,_,_,_,_,i,j,k,l,eq⟩ := h
  rw [← eq]
  exact auxiliary_corner i j k l

theorem copy_defect {x y a b common u : ℝ}
    (hx : |x+common| ≤ 10*u) (hy : |y+common| ≤ 10*u)
    (tx : |x-a/4| ≤ 8*u) (ty : |y-b/4| ≤ 8*u) : |a-b| ≤ 144*u := by
  simp only [abs_le] at *
  constructor <;> linarith

/-- The distinguished copy is the original one, so only n-1 comparisons are paid. -/
theorem copy_sum {n : ℕ} {x block T u : ℝ} {r : Fin (n+1) → ℝ}
    (base : r 0 = x) (other : ∀ i, |r i-x| ≤ 144*u)
    (add : |block - ∑ i, r i| ≤ 8*((n:ℝ)+2)*u) (total : |block| ≤ T) :
    ((n:ℝ)+1)*|x| ≤ T + 8*((n:ℝ)+2)*u + 144*n*u := by
  have h := (abs_sum_le_sum_abs (fun i : Fin n => r i.succ - x) univ).trans
    (sum_le_sum (fun i _ => other i.succ))
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
  rw [Fin.sum_univ_succ,base] at add
  simp only [abs_le] at h add total
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; linarith
  · rw [abs_of_nonpos hx]; linarith

def Replicated (z T u : ℝ) (n : ℕ) := ∃ block : ℝ, ∃ r : Fin (n+1) → ℝ,
  r 0 = z ∧ (∀ i, |r i-z| ≤ 144*u) ∧
  |block - ∑ i, r i| ≤ 8*((n:ℝ)+2)*u ∧ |block| ≤ T

theorem finite_support {z T u t : ℝ} {n : ℕ} (hu : 0 ≤ u) (ht : 0 ≤ T)
    (size : 1 ≤ 2*t*((n:ℝ)+1)) (h : Replicated z T u n) :
    |z| ≤ 8*t*T + 256*u := by
  obtain ⟨_,_,a,b,c,d⟩ := h
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  have hnt := mul_le_mul_of_nonneg_right size ht
  have H := copy_sum a b c d
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hu]

theorem infinite_support {z T u : ℝ} (hu : 0 ≤ u)
    (h : ∀ n : ℕ, 3 ≤ n → Replicated z T u n) : |z| ≤ 256*u := by
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (T / (|z|-256*u))
  rw [div_lt_iff₀ (by linarith)] at hn
  obtain ⟨_,_,a,b,c,d⟩ := h (n+3) (by omega)
  have H := copy_sum a b c d
  push_cast at H
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hu]

theorem row_flip {z u : ℝ} (h : |z-(-z)| ≤ 144*u) : |z| ≤ 72*u := by
  simp only [abs_le] at *
  constructor <;> linarith

theorem chain_step {a b z x y r s u : ℝ}
    (left : |a-r| ≤ 3*u) (right : |b-s| ≤ 3*u)
    (plus : |r-z-x/2| ≤ 256*u) (minus : |s-z+x/2| ≤ 256*u)
    (step : y = a-b) : |y-x| ≤ (6+512)*u := by
  simp only [abs_le] at *
  constructor <;> linarith

theorem telescope {n : ℕ} (h : n ≤ 32) {f g : ℕ → ℝ} {u x : ℝ} (hu : 0 ≤ u)
    (step : ∀ i < n, |f i - f (i+1) - g i| ≤ (6+512)*u)
    (ends : |x-(f 0-f n)| ≤ 6*u) :
    |x - ∑ i ∈ range n, g i| ≤ 2^15*u := by
  have c := (abs_sum_le_sum_abs (fun i => f i - f (i+1) - g i) (range n)).trans
    (sum_le_sum (fun i hi => step i (mem_range.mp hi)))
  rw [sum_sub_distrib,sum_range_sub' f,sum_const,card_range,nsmul_eq_mul] at c
  have hn : (n : ℝ) ≤ 32 := by exact_mod_cast h
  simp only [abs_le] at ends c ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_right hn hu]

/- The same rows (or columns) must work for the two arguments and their sum. -/
omit [NormedSpace ℝ X] in
theorem rectangle {F : X → ℝ} {n : ℕ} (g : Fin n → X → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hn : n ≤ 32)
    (merge : Growth (fun x => F x - ∑ i, g i x) (2^15*u))
    (row : ∀ i, OnBall (g i) (256*u)) : OnBall F (2^20*u) := by
  intro x y hx hy
  have b (z : X) (r : ℝ) (hz : ‖z‖ ≤ r) :
      |F z - ∑ i, g i z| ≤ 2^15*u*r :=
    (merge z).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have a := abs_le.mp (b x 1 hx)
  have d := abs_le.mp (b y 1 hy)
  have e := abs_le.mp (b (x+y) (1+1) ((norm_add_le _ _).trans (add_le_add hx hy)))
  have s := (abs_sum_le_sum_abs (fun i => defect (g i) x y) univ).trans
    (sum_le_sum (fun i _ => row i x y hx hy))
  simp only [defect,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_le] at s ⊢
  have hn' : (n : ℝ) ≤ 32 := by exact_mod_cast hn
  constructor <;> linarith [mul_le_mul_of_nonneg_right hn' hu]

/-- At each starting point one abelian functional is used throughout the tail. -/
structure DigitPath (F L R O : X → ℝ) (u : ℝ) (x : X) where
  valid : X → Prop
  start : valid x
  functional : X →ₗ[ℝ] ℝ
  near : ∀ y, valid y → |F y - functional y| ≤ 2*u
  unit : ∀ y, valid y → ‖y‖ ≤ 1
  next : ∀ y, valid y → ∃ p q z, valid z ∧ ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 ∧ ‖p-q‖ ≤ 1 ∧
    y = (1/2:ℝ) • ((p-q)+z) ∧
    |F p - functional p| ≤ u ∧ |F q - functional q| ≤ u ∧
    Reflected (F p) (L p) (R p) (O p) u ∧ Reflected (F q) (L q) (R q) (O q) u

theorem digit_merge {L : X → ℝ} {u : ℝ} (h : Homog L) (a : OnBall L (2^20*u))
    {p q z : X} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hs : ‖p-q‖ ≤ 1) :
    |L ((p-q)+z) - L p + L q - L z| ≤ 2*2^20*u := by
  have b := a p (-q) hp (by rwa [norm_neg])
  rw [defect, ← sub_eq_add_neg, homog_neg h] at b
  have c := a _ _ hs hz
  simp only [defect,abs_le] at b c ⊢
  constructor <;> linarith


theorem three_errors {x y z l r o a b c u : ℝ}
    (h : |x-y-z| ≤ 14*u) (hl : |l-a| ≤ 2*2^20*u)
    (hr : |r-b| ≤ 2*2^20*u) (ho : |o-c| ≤ 2*2^20*u) :
    |x-l-r-o - (y-a-b-c) - z| ≤ (14+6*2^20)*u := by
  simp only [abs_le] at *
  constructor <;> linarith

theorem path_bound {F L R O : X → ℝ} {u B : ℝ} {x : X}
    (hb : 0 ≤ B) (_hu : 0 ≤ u)
    (g : Growth F B) (gl : Growth L B) (gr : Growth R B) (go : Growth O B)
    (hl : Homog L) (hr : Homog R) (ho : Homog O)
    (al : OnBall L (2^20*u)) (ar : OnBall R (2^20*u)) (ao : OnBall O (2^20*u))
    (w : DigitPath F L R O u x) :
    |F x - L x - R x - O x| ≤ (16+6*2^20)*u := by
  let v := fun z => w.functional z - L z - R z - O z
  let s := {t : ℝ | ∃ z, w.valid z ∧ t = |v z|}
  have b : BddAbove s := by
    refine ⟨4*B+2*u,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have t (f : X → ℝ) (a : Growth f B) := abs_le.mp
      ((a z).trans (mul_le_of_le_one_right hb (w.unit z hz)))
    have h := abs_le.mp (w.near z hz)
    unfold v
    exact abs_le.mpr ⟨by linarith [t _ g,t _ gl,t _ gr,t _ go],
      by linarith [t _ g,t _ gl,t _ gr,t _ go]⟩
  have step : ∀ t ∈ s, t ≤ (sSup s + (14+6*2^20)*u)/2 := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨p,q,z,hz,hp,hq,hs,rfl,ep,eq,rp,rq⟩ := w.next y hy
    have dp := reflected_split _hu rp
    have dq := reflected_split _hu rq
    have diff : |w.functional p - w.functional q -
        (L p-L q + (R p-R q) + (O p-O q))| ≤ 14*u := by
      simp only [abs_le] at ep eq dp dq ⊢
      constructor <;> linarith
    have H := three_errors (x := w.functional p - w.functional q + w.functional z)
      (y := w.functional z) (z := L p-L q + (R p-R q) + (O p-O q))
      (a := L z) (b := R z) (c := O z)
      (l := L ((p-q)+z) - L p + L q)
      (r := R ((p-q)+z) - R p + R q)
      (o := O ((p-q)+z) - O p + O q)
      (by simpa only [add_sub_cancel_right] using diff)
      (digit_merge hl al hp hq (w.unit z hz) hs)
      (digit_merge hr ar hp hq (w.unit z hz) hs)
      (digit_merge ho ao hp hq (w.unit z hz) hs)
    have T := le_csSup b (show |v z| ∈ s from ⟨z,hz,rfl⟩)
    unfold v at T ⊢
    rw [map_smul,smul_eq_mul,map_add,map_sub,hl,hr,ho]
    simp only [abs_le] at H T ⊢
    constructor <;> linarith
  have m : |v x| ∈ s := ⟨x,w.start,rfl⟩
  have upper := csSup_le (show s.Nonempty from ⟨_,m⟩) step
  have h := abs_le.mp (le_csSup b m)
  unfold v at h
  have e := abs_le.mp (w.near x w.start)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end EMG
