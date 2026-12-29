import Mathlib.Tactic

noncomputable section
namespace EMG.Final

inductive Mode where
  | unrestricted | localBorel
  deriving DecidableEq

open Mode

def complexTwo : Mode → ℝ
  | unrestricted => 1480
  | localBorel => 263

def realTwo : Mode → ℝ
  | unrestricted => 4210
  | localBorel => 557

def rankOne : Mode → ℝ
  | unrestricted => 2632
  | localBorel => 633

def two (realCase : Bool) (b : Mode) := if realCase then realTwo b else complexTwo b
def three (realCase : Bool) (b : Mode) :=
  2 * (rankOne b + if realCase then 0 else 3*(18 + complexTwo b)) + 29 + 2
def pair (realCase : Bool) (b : Mode) := 5 + 2*two realCase b

def axes (realCase : Bool) (b : Mode) :=
  if realCase then realTwo b + 5*complexTwo b + 1 else complexTwo b

def position (realCase : Bool) (b : Mode) := 1 + rankOne b + 18 + axes realCase b

def low (realCase : Bool) (b : Mode) :=
  6*position realCase b + 3*(2*(4 + two realCase b) + 2) + 29

def binary : ℝ := 2*2+4*(2-1)
def ternary : ℝ := 2*3+4*(3-1)
def sparse : ℝ := 2+(2+4)/2
def tree : ℝ := 4*(3*binary+ternary+sparse+sparse/2)+8+2
def rectangle : ℝ := tree+3+8+2*sparse+2
def regroup : ℝ := 9+58+2*18+4+2*18
def odd (k : ℕ) := 2*(k:ℝ)*rectangle
def step (k : ℕ) := odd k + 4*(regroup+2)
def terminal (k : ℕ) := 2*step k + 4*odd k + 7*29 + 16
def middle : ℝ := 15*rectangle + 5*(regroup+2+2) + 29
def infiniteCost : ℝ := 12*rectangle+2+2*(regroup+2)+1+2*(2*rectangle+1)
def exceptional (b : Mode) := 5*three true b + 29 + 39*complexTwo b

def mirror : ℝ := 870015/1000000
def mixed : ℝ := 69362/100000
def loss (n : ℕ) := mixed * mirror^(n-2)
def price (n : ℕ) :=
  (n*step 4 + terminal 4 + 29+1 + 58*loss n) / (1-loss n)
def total (r : Bool) (b : Mode) := 29 + low r b + middle + 42567 + infiniteCost + 4

theorem local_costs :
    (three false unrestricted, three false localBorel, three true unrestricted,
      three true localBorel) = (14283,2983,5295,1297) ∧
    (pair false unrestricted,pair false localBorel,pair true unrestricted,
      pair true localBorel) = (2965,531,8425,1119) := by
  norm_num [pair,two,three,rankOne,complexTwo,realTwo]

theorem row_costs : tree = 192 ∧ rectangle = 215 ∧ regroup = 143 ∧
    odd 4 = 1720 ∧ step 4 = 2300 ∧ terminal 4 = 11699 ∧
    middle = 3989 ∧ infiniteCost = 3735 := by
  norm_num [tree,binary,ternary,sparse,rectangle,regroup,odd,step,terminal,middle,infiniteCost]

theorem low_costs :
    low false unrestricted = 33725 ∧ low false localBorel = 7127 ∧
    low true unrestricted = 110891 ∧ low true localBorel = 18551 := by
  norm_num [low,position,rankOne,two,axes,realTwo,complexTwo]

theorem contractions :
    0 < loss 7 ∧ loss 7 < 1 ∧ mirror^4 < 0.574 ∧ mirror*mixed < 0.604 := by
  norm_num [loss,mirror,mixed]

theorem ceiling : 42566 < price 7 ∧ price 7 ≤ 42567 ∧ price 7 < price 8 := by
  norm_num [price,row_costs.2.2.2.2.1,row_costs.2.2.2.2.2.1,loss,mirror,mixed]

theorem large_cost {d ε : ℝ} (he : 0 ≤ ε)
    (h : d ≤ 7*2300*ε + loss 7*(2*d+116*ε)/2 + (11699+29+1)*ε) :
    d ≤ 42567*ε := by
  have hp := sub_pos.mpr contractions.2.1
  have k := (div_le_iff₀ hp).mp (show (7*2300+11699+29+1+58*loss 7)/(1-loss 7) ≤ 42567 by
    simpa only [price,row_costs.2.2.2.2.1,row_costs.2.2.2.2.2.1,Nat.cast_ofNat] using ceiling.2.1)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,mul_le_mul_of_nonneg_right k he]

theorem combined :
    total false unrestricted = 84049 ∧ total false localBorel = 57451 ∧
    total true unrestricted = 161215 ∧ total true localBorel = 68875 := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := row_costs
  obtain ⟨h,i,j,k⟩ := low_costs
  norm_num [total,a,b,h,i,j,k]

theorem jordan_costs :
    exceptional unrestricted = 84224 ∧ exceptional localBorel = 16771 ∧
    total true unrestricted + exceptional unrestricted + 1 = 245440 ∧
    total true localBorel + exceptional localBorel + 1 = 85647 := by
  norm_num [combined.2.2.1,combined.2.2.2,exceptional,three,rankOne,complexTwo]

end EMG.Final
