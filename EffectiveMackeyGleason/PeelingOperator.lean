import EffectiveMackeyGleason.Peeling
import EffectiveMackeyGleason.RectanglePath

/-! Coordinate reflections on a possibly nonunital corner. -/
noncomputable section
namespace EMG.Peeling
open Operator

variable {M : Type*} [CStarAlgebra M] {e f p : M} {r : ℕ → M} {n : ℕ}
  {μ : M → ℝ} {B ε : ℝ}

def inside (a p : M) := Projection p ∧ a * p = p

def flip (a x : M) := mirror a * x * mirror a

def entry (a b : M) (L : M →L[ℝ] ℝ) : M →L[ℝ] ℝ where
  toFun x := L ((2 : ℝ) • (a * x * b))
  map_add' := by intros; simp [mul_add,add_mul,smul_add]
  map_smul' := by intros; simp [mul_smul_comm,smul_mul_assoc]; ring
  cont := by fun_prop

theorem in_reverse {a : M} (ha : Projection a) (h : inside a p) : p * a = p := by
  have k := congrArg star h.2
  rwa [star_mul,ha.1,h.1.1] at k

theorem in_flip {a : M} (ha : Projection a) (he : Projection e) (le : e * a = e)
    (h : inside a p) : inside a (flip e p) := by
  have t : a * e = e := by
    have k := congrArg star le
    rwa [star_mul,ha.1,he.1] at k
  have c : a * mirror e = mirror e * a := by
    simp only [mirror,mul_sub,sub_mul,mul_one,one_mul,t,le]
  refine ⟨turn_proj he h.1,?_⟩
  unfold flip
  rw [← mul_assoc,← mul_assoc,c,mul_assoc (mirror e) a,h.2]

theorem opposite_flip (he : Projection e) (hf : Projection f) (ef : e * f = 0)
    (h : inside (e + f) p) : flip f p = flip e p := by
  have a := h.2
  have b := in_reverse (add_cut he hf ef) h
  rw [add_mul] at a
  rw [mul_add] at b
  have l : mirror f * p = -(mirror e * p) := by
    simp only [mirror,sub_mul,one_mul]
    calc
      _ = (p - f * p - f * p) + ((e * p + f * p - p) + (e * p + f * p - p)) := by
        rw [a]; abel
      _ = _ := by abel
  have t : p * mirror f = -(p * mirror e) := by
    simp only [mirror,mul_sub,mul_one]
    calc
      _ = (p - p * f - p * f) + ((p * e + p * f - p) + (p * e + p * f - p)) := by
        rw [b]; abel
      _ = _ := by abel
  unfold flip
  rw [l,neg_mul,mul_assoc,t,mul_neg,neg_neg,mul_assoc]

theorem walk_eq (w : RowCuts f n r) (x : M) (k : ℕ) (hk : k ≤ n) :
    EMG.Peeling.walk (fun i => flip (r i)) x k = Operator.walk w x k := by
  induction k with
  | zero => exact (walk_zero w x).symm
  | succ k ih =>
    rw [EMG.Peeling.walk, ih (by omega), walk_step w x hk]
    rfl

theorem left_disjoint (hf : Projection f) (ef : e * f = 0) (w : RowCuts f n r)
    {k : ℕ} (hk : k < n) : e * r k = 0 := by
  have t := congrArg star (w.inside hk)
  rw [star_mul,hf.1,(w.proj k hk).1] at t
  rw [← t,← mul_assoc,ef,zero_mul]

theorem entry_fixed (hf : Projection f) (ef : e * f = 0) (w : RowCuts f n r)
    {j k : ℕ} (hj : j < n) (hk : k < j) (L : M →L[ℝ] ℝ) (x : M) :
    entry e (r j) L (flip (r k) x) = entry e (r j) L x := by
  have l : e * mirror (r k) = e := by
    simp [mirror,mul_sub,left_disjoint hf ef w (hk.trans hj)]
  have t : mirror (r k) * r j = r j := by
    simp [mirror,sub_mul,w.ortho k (hk.trans hj) j hj hk.ne]
  change L ((2 : ℝ) • (e * (mirror (r k) * x * mirror (r k)) * r j)) =
    L ((2 : ℝ) • (e * x * r j))
  rw [← mul_assoc,← mul_assoc,l,mul_assoc _ (mirror (r k)),t]

/-- The input is a fixed fit of each double odd coordinate, with
the same functional used on every conjugate of the projection. -/
def axes (he : Projection e) (hf : Projection f) (ef : e * f = 0)
    (w : RowCuts f n r) (L : ℕ → M →L[ℝ] ℝ)
    (h : ∀ i < n, ∀ x, inside (e + f) x →
      |pair μ (flip e) (flip (r i)) x - L i ((2 : ℝ) • (e * x * r i))| ≤ B * ε) :
    Row μ n B ε where
  valid := inside (e + f)
  T := flip e
  F i := flip (r i)
  term i := entry e (r i) (L i)
  preserve := by
    intro k hk x hx
    refine in_flip (add_cut he hf ef) (w.proj k hk) ?_ hx
    rw [mul_add,reverse_zero he (w.proj k hk) (left_disjoint hf ef w hk),w.inside hk,zero_add]
  reflect := by
    intro x hx
    rw [walk_eq w x n le_rfl,walk_end w hf]
    exact opposite_flip he hf ef hx
  twice := fun x _ => turn_twice he x
  stable := fun _ hj _ hk x _ => entry_fixed hf ef w hj hk _ x
  localFit := h

theorem row_estimate (he : Projection e) (hf : Projection f) (ef : e * f = 0)
    (w : RowCuts f n r) (L : ℕ → M →L[ℝ] ℝ)
    (h : ∀ i < n, ∀ x, inside (e + f) x →
      |pair μ (flip e) (flip (r i)) x - L i ((2 : ℝ) • (e * x * r i))| ≤ B * ε)
    (hp : inside (e + f) p) :
    |(μ p - μ (turn he p)) / 2 -
      (∑ i ∈ Finset.range n, entry e (r i) (L i)) p| ≤ n * B * ε :=
  (axes he hf ef w L h).estimate hp

end EMG.Peeling
