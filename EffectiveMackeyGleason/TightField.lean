import EffectiveMackeyGleason.SharpField

noncomputable section
namespace EMG.TightField
open Real
open SharpField (Peak TwoAngles PlaneTest chord two_angles plane_test absorb)

variable {X : Type*} {f g : X → ℝ} {b c e H M N u : ℝ}

inductive Branch where
  | unrestricted
  | borel

namespace Branch

def realH : Branch → ℝ
  | .unrestricted => 72
  | .borel => 6.7

def complexH : Branch → ℝ
  | .unrestricted => 66
  | .borel => 4

def blochB : Branch → ℝ
  | .unrestricted => 0.521
  | .borel => 0.385

def blochD : Branch → ℝ
  | .unrestricted => 0.849
  | .borel => 0.745

def planeB : Branch → ℝ
  | .unrestricted => 0.377
  | .borel => 0.31

def rankB : Branch → ℝ
  | .unrestricted => 0.445
  | .borel => 0.321

def rankD : Branch → ℝ
  | .unrestricted => 0.789
  | .borel => 0.705

def realPair : Branch → ℝ
  | .unrestricted => 4210
  | .borel => 557

def complexPair : Branch → ℝ
  | .unrestricted => 1480
  | .borel => 263

def realLine : Branch → ℝ
  | .unrestricted => 2632
  | .borel => 633

def realFull : Branch → ℝ
  | .unrestricted => 5295
  | .borel => 1297

def complexFull : Branch → ℝ
  | .unrestricted => 14283
  | .borel => 2983

def complexLine (i : Branch) := i.realLine + 3*(18+i.complexPair)

theorem real_account (i : Branch) : 2*i.realLine+31 = i.realFull := by
  cases i <;> norm_num [realLine,realFull]

theorem complex_account (i : Branch) : 2*i.complexLine+31 = i.complexFull := by
  cases i <;> norm_num [complexLine,realLine,complexPair,complexFull]

end Branch

def anchorFee (H : ℝ) := 29+3*(18+(29+1)/2)+(29+2*18+4*H)+4

theorem planes {L : ℝ} (hm : Peak f M) (hn : Peak g N)
    (h : PlaneTest f c b 29 H e) (j : PlaneTest g c b 18 H e)
    (he : 0 ≤ e) (hH : 0 ≤ H) (hb : 0 ≤ b) (hu : chord c b ≤ u)
    (lo : 0 ≤ SharpField.weight c) (hi : SharpField.weight c ≤ 1)
    (hq : u+b*(1-SharpField.weight c) < 1)
    (fee : 2*H*(1+3*b+u)+b*(SharpField.weight c*(29+18)+6) ≤ (1-(u+b*(1-SharpField.weight c)))*L) :
    M+N ≤ L*e := by
  apply absorb he hq fee
  linarith [plane_test hm h he hH hb hu lo hi,plane_test hn j he hH hb hu lo hi]


open Branch

theorem bloch_peak (i : Branch) (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.88807 i.blochB i.blochD 67 i.complexH e) :
    M ≤ (i.complexPair-30)*e := by
  cases i
  · apply two_angles (u := 0.5882788965) (v := 0.4613655168) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;> norm_num [blochB,blochD,complexH,complexPair]
  · apply two_angles (u := 0.6814771457) (v := 0.4814568517) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;> norm_num [blochB,blochD,complexH,complexPair]

theorem rank_peak (i : Branch) (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.886 i.rankB i.rankD (anchorFee i.realH) i.realH e) :
    M ≤ i.realLine*e := by
  cases i
  · apply two_angles (u := 0.63991015) (v := 0.4737224927) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;> norm_num [rankB,rankD,realH,realLine,anchorFee]
  · apply two_angles (u := 0.7309097072) (v := 0.4977599824) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;> norm_num [rankB,rankD,realH,realLine,anchorFee]

theorem plane_peak (i : Branch) (he : 0 ≤ e) (hm : Peak f M) (hn : Peak g N)
    (h : PlaneTest f 0.61803 i.planeB 29 i.realH e)
    (j : PlaneTest g 0.61803 i.planeB 18 i.realH e) :
    M+N ≤ (i.realPair-30)*e := by
  cases i
  · apply planes (u := 0.822273909) hm hn h j he <;>
      (try rw [chord,sqrt_le_iff]) <;> norm_num [planeB,realH,realPair,SharpField.weight]
  · apply planes (u := 0.84434673) hm hn h j he <;>
      (try rw [chord,sqrt_le_iff]) <;> norm_num [planeB,realH,realPair,SharpField.weight]

def PairPieces (p m e : ℝ) : Prop :=
  ∃ x y t s : ℝ, |p-x-t| ≤ e ∧ |s-p-y| ≤ e ∧ |t| ≤ 29*e ∧ |s| ≤ 29*e ∧ |(x-y)/2| ≤ m

def FullPieces (p m e : ℝ) : Prop :=
  ∃ x y t s : ℝ, |p-x-t| ≤ e ∧ |s-t-y| ≤ e ∧ |x| ≤ m ∧ |y| ≤ m ∧ |s| ≤ 29*e

theorem pair_bound {p : ℝ} (pieces : PairPieces p M e) : |p| ≤ M+30*e := by
  obtain ⟨x,y,t,s,a,b,c,d,l⟩ := pieces
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp a,abs_le.mp b,abs_le.mp c,abs_le.mp d,abs_le.mp l]

theorem full_bound {p : ℝ} (pieces : FullPieces p M e) : |p| ≤ 2*M+31*e := by
  obtain ⟨x,y,t,s,a,b,c,d,l⟩ := pieces
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp a,abs_le.mp b,abs_le.mp c,abs_le.mp d,abs_le.mp l]


theorem equal_pair {x y t : ℝ} (hs : |(x-y)/2| ≤ 18*e) (ht : |t| ≤ 29*e)
    (hj : |t-x-y| ≤ e) : |x| ≤ (18+(29+1)/2)*e := by
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hs,abs_le.mp ht,abs_le.mp hj]


end EMG.TightField
