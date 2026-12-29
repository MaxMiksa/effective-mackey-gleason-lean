import EffectiveMackeyGleason.Compression
import EffectiveMackeyGleason.Replication

noncomputable section
namespace EMG.Accounts
open Finset Compression

/-- Packing data for a local defect supremum. A large support needs no
copies. Otherwise compare the original and each copy in a common corner. -/
def Packing (T a z u m : ℝ) : Prop :=
  (T ≤ z ∧ 1 ≤ 8*(a+1/m)) ∨
  ∀ t : ℝ, 0 < t → ∃ (n : ℕ) (block : ℝ) (r : Fin (n+1) → ℝ),
    T ≤ |r 0|+t ∧ 1 ≤ 2*(a+1/m)*((n:ℝ)+1) ∧
    (∀ i, ∃ x y common : ℝ, CornerTest x common u ∧ CornerTest y common u ∧
      |x-r i/4| ≤ 8*u ∧ |y-r 0/4| ≤ 8*u) ∧
    |block - ∑ i, r i| ≤ 8*((n:ℝ)+2)*u ∧ |block| ≤ z

variable {a z u m T b H value fee : ℝ}

theorem support (hz : 0 ≤ z) (hu : 0 ≤ u) (p : Packing T a z u m) :
    T ≤ 8*(a+1/m)*z + 256*u := by
  rcases p with ⟨h,k⟩ | p
  · linarith only [h,hu,mul_le_mul_of_nonneg_right k hz]
  by_contra! bad
  let t := (T-(8*(a+1/m)*z+256*u))/2
  obtain ⟨n,B,r,close,size,cmp,err,total⟩ := p t (by unfold t; linarith)
  have rpl : Replicated (r 0) z u n := by
    refine ⟨B,r,rfl,fun i => ?_,err,total⟩
    obtain ⟨_,_,_,h,k,l,s⟩ := cmp i
    exact copy_defect (corner_bound h) (corner_bound k) l s
  unfold t at close
  linarith only [finite_support hu hz size rpl,close,bad]

/-- The six signed errors before the scalar triangle inequality. -/
def Internal (fee T b u : ℝ) : Prop :=
  ∃ p c o x e f W : ℝ, W ≤ 8 ∧ fee ≤ |p+c+o+x+e+f| ∧
    |p| ≤ 6*W*u ∧ |c| ≤ 2*remCost depth*T ∧ |o| ≤ 2^20*b*(W+remCost depth)*u ∧
    |x| ≤ 8*W*u ∧ |e| ≤ b*(remCost depth+8/grid)*T ∧ |f| ≤ b*(remCost depth+8/grid)*T

theorem internal_bound (hu : 0 ≤ u) (hb : 0 ≤ b) (h : Internal fee T b u) :
    fee ≤ (128+9*2^20*b)*u + internal b (remCost depth)*T := by
  obtain ⟨_,_,_,_,_,_,_,w,bound,p,c,o,x,e,f⟩ := h
  exact bound.trans (internal_charge w (rem_bounds depth le_rfl).2.2 hu hb p c o x e f)

/-- The two sums in a threshold split are opposite, not merely close. -/
def Split (v w e a z u m : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ 9 ∧ ∃ high low y P Q t : ℝ,
    |e-high-low| ≤ 12*w*u ∧ |high-y| ≤ 4*w*P ∧ |low-(-y)| ≤ 6*lam*w*Q ∧
    lam*w*t ≤ 2*a*v ∧ Packing P t z u m ∧ Packing Q a z u m

theorem split_charge {v w e : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) (s : Split v w e a z u m) :
    |e| ≤ nodeCoeff a v w m*z + 2^15*u := by
  obtain ⟨hw,h9,_,_,_,_,_,_,i,j,k,t,p,q⟩ := s
  exact (high_low i j k (neg_neg _).symm).trans
    (node_charge hw h9 hu hz t (support hz hu p) (support hz hu q))

structure Merge (value a H z u m b : ℝ) where
  levels : Finset ℕ
  size : (levels.card : ℝ) = b
  blocks : ℕ → Finset ℕ
  disjoint : (levels : Set ℕ).PairwiseDisjoint blocks
  count : ((levels.biUnion blocks).card : ℝ) ≤ m
  mass : 0 ≤ a
  weight : ℕ → ℝ
  trace : ℕ → ℝ
  error : ℕ → ℝ
  totalWeight : ∀ j ∈ levels, ∑ i ∈ blocks j, weight i ≤ 9
  totalTrace : ∀ j ∈ levels, ∑ i ∈ blocks j, trace i ≤ H + remCost depth
  shift : |value - ∑ i ∈ levels.biUnion blocks, error i| ≤ 6*8*u
  split : ∀ i ∈ levels.biUnion blocks, Split (trace i) (weight i) (error i) a z u m

def coefficient (q : Merge value a H z u m b) :=
  ∑ i ∈ q.levels.biUnion q.blocks, nodeCoeff a (q.trace i) (q.weight i) m

theorem level_bound (hm : 0 < m) (q : Merge value a H z u m b) :
    coefficient q ≤ b*(64*a*(H+remCost depth)/lam + 288/m + 432*lam*(a+1/m)) := by
  rw [coefficient,sum_biUnion q.disjoint]
  have s := sum_le_sum (s:=q.levels) (fun j hj =>
    merge_level q.mass hm (q.totalWeight j hj) (q.totalTrace j hj))
  rwa [sum_const,nsmul_eq_mul,q.size] at s

theorem merge_charge (hu : 0 ≤ u) (hz : 0 ≤ z) (q : Merge value a H z u m b) :
    |value| ≤ coefficient q*z + (48+2^15*m)*u :=
  leaf_charge (c:=fun i => nodeCoeff a (q.trace i) (q.weight i) m)
    (e:=q.error) hu le_rfl q.count q.shift rfl (fun i hi => split_charge hu hz (q.split i hi))

end EMG.Accounts
