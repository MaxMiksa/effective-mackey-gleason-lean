import EffectiveMackeyGleason.SharedCosts
import EffectiveMackeyGleason.Spectral

/-! The finite sign calculation for a four-coordinate cut. -/
noncomputable section
namespace EMG.SharedFour
open SharedCosts

variable {b e x y z t : ℝ}

/-- With the first sign already antisymmetrized, complementary sign sets
give opposite values. Thus four values suffice on the three-dimensional cube.
The three coordinates of the linear approximant are unchanged by the other flips. -/
def Cube (x B : ℝ) : Prop :=
  ∃ a c d u v w : ℝ,
    |(x-a)/2-u| ≤ B ∧ |(c+d)/2-u| ≤ B ∧
    |(x-c)/2-v| ≤ B ∧ |(a+d)/2-v| ≤ B ∧
    |(x-d)/2-w| ≤ B ∧ |(a+c)/2-w| ≤ B ∧ u+v+w = 0

theorem cube_average {x a c d u v w : ℝ} :
    x - (u+v+w) =
      (2*((x-a)/2-u) + ((c+d)/2-u))/3 +
      (2*((x-c)/2-v) + ((a+d)/2-v))/3 +
      (2*((x-d)/2-w) + ((a+c)/2-w))/3 := by ring

theorem cube_bound {a c d u v w B : ℝ}
    (i : |(x-a)/2-u| ≤ B) (j : |(c+d)/2-u| ≤ B)
    (k : |(x-c)/2-v| ≤ B) (l : |(a+d)/2-v| ≤ B)
    (m : |(x-d)/2-w| ≤ B) (n : |(a+c)/2-w| ≤ B) :
    |x-(u+v+w)| ≤ 3*B := by
  rw [cube_average (a := a) (c := c) (d := d)]
  have avg {r s : ℝ} (hr : |r| ≤ B) (hs : |s| ≤ B) : |(2*r+s)/3| ≤ B := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hr,abs_le.mp hs]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (avg i j),abs_le.mp (avg k l),abs_le.mp (avg m n)]

theorem Cube.bound {B : ℝ} (h : Cube x B) : |x| ≤ 3*B := by
  obtain ⟨a,c,d,u,v,w,i,j,k,l,m,n,s⟩ := h
  simpa only [s,sub_zero] using cube_bound i j k l m n

def Square (x B : ℝ) : Prop := ∃ a : ℝ, |(x-a)/2| ≤ B ∧ |(x+a)/2| ≤ B

theorem square_bound {a u v B : ℝ} (i : |(x-a)/2-u| ≤ B) (j : |(x+a)/2-v| ≤ B) :
    |x-(u+v)| ≤ 2*B := by
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp i,abs_le.mp j]

theorem Square.bound {B : ℝ} (h : Square x B) : |x| ≤ 2*B := by
  obtain ⟨a,i,j⟩ := h
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp i,abs_le.mp j]

/-- The two odd parts use the same auxiliary functional up to a mesh error.
The even parts are compared to half the same unit value. -/
structure Comparison (x b e δ : ℝ) where
  input : ℝ
  reflected : ℝ
  grid : ℝ
  reverseGrid : ℝ
  unit : ℝ
  first : ℝ
  second : ℝ
  inputOdd : |(input-reflected)/2-first| ≤ b*e
  gridOdd : |(grid-reverseGrid)/2-second| ≤ b*e
  mesh : |first-second| ≤ δ
  inputEven : |input+reflected-unit| ≤ e
  gridEven : |grid+reverseGrid-unit| ≤ 5*e + 2*δ
  joins : |x-(input-grid)| ≤ 4*e

theorem Comparison.bound {δ : ℝ} (c : Comparison x b e δ) :
    |x| ≤ (2*b+7)*e + 2*δ := by
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp c.inputOdd,abs_le.mp c.gridOdd,
    abs_le.mp c.mesh,abs_le.mp c.inputEven,abs_le.mp c.gridEven,abs_le.mp c.joins]

def EvenStep (x b e : ℝ) : Prop := ∀ δ : ℝ, 0 < δ → Nonempty (Comparison x b e δ)

theorem EvenStep.bound (he : 0 ≤ e) (h : EvenStep x b e) : |x| ≤ (2*b+10)*e := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨c⟩ := h (δ/2) (by positivity)
  linarith [c.bound]

/-- The residual after subtracting the fixed off-diagonal and diagonal
functionals. All three even comparisons are local to this projection. -/
def Peeling (x b e : ℝ) : Prop :=
  ∃ a c d u v w t : ℝ, Cube a (b*e) ∧ Square c (b*e) ∧ |d| ≤ b*e ∧
    EvenStep u b e ∧ EvenStep v b e ∧ EvenStep w b e ∧ |t| ≤ 29*e ∧
    x = a+c+d+u+v+w+t

theorem Peeling.bound (he : 0 ≤ e) (h : Peeling x b e) : |x| ≤ four b * e := by
  obtain ⟨a,c,d,u,v,w,t,i,j,k,l,m,n,r,rfl⟩ := h
  unfold four
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp i.bound,abs_le.mp j.bound,abs_le.mp k,
    abs_le.mp (l.bound he),abs_le.mp (m.bound he),abs_le.mp (n.bound he),abs_le.mp r]

theorem fourth_fit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Spectrum X} {m : X → ℝ} {φ : X →L[ℝ] ℝ} (he : 0 ≤ e)
    (peel : ∀ p, S.proj p → Peeling (m p-φ p) b e) : Fits S m φ (four b * e) :=
  fun p hp => (peel p hp).bound he

theorem low_orders {K : ℝ} (he : 0 ≤ e) (hb : b ≤ 147)
    (third : |x| ≤ K*e) (fourth : Peeling y b e) (join : |z-x-y| ≤ e) :
    |z| ≤ (K+1823+1)*e := by
  have h := fourth.bound he
  unfold four at h
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp h,abs_le.mp third,abs_le.mp join,
    mul_le_mul_of_nonneg_right hb he]

end EMG.SharedFour
