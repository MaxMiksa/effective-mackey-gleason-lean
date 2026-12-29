import EffectiveMackeyGleason.SharedThree

/-! Position estimates on the complex, mixed and octonionic pieces. -/
noncomputable section
namespace EMG.SharedThree
open SharedCosts SharedAngles TightField
open SharpField (Step chord peak_exists TwoAngles)

variable {X : Type*} {f : X → ℝ} {B e K : ℝ}

/-- Count active directions and binary joins separately. The vertical
direction costs no calibration but participates in a join. -/
inductive Grouped (f : X → ℝ) (e : ℝ) : ℕ → ℕ → X → Prop
  | vertical {x} : f x = 0 → Grouped f e 0 0 x
  | active {x} : |f x| ≤ 18*e → Grouped f e 1 0 x
  | merge {i j k l x y z} : Grouped f e i j x → Grouped f e k l y →
      |f z - f x - f y| ≤ e → Grouped f e (i+k) (j+l+1) z

theorem Grouped.bound {i j : ℕ} {x : X} (h : Grouped f e i j x) :
    |f x| ≤ (18*(i:ℝ)+j)*e := by
  induction h with
  | vertical eq => simp [eq]
  | active a => simpa using a
  | merge _ _ a left right =>
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp left,abs_le.mp right,abs_le.mp a]

inductive Fibre
  | complex
  | mixed
  | albert

namespace Fibre

def angle : Fibre → ℝ
  | complex => 0.888073
  | mixed => 0.866025
  | albert => 0.822663

def directions : Fibre → ℕ
  | complex => 2
  | mixed => 4
  | albert => 8

def joins : Fibre → ℕ
  | complex => 2
  | mixed => 4
  | albert => 7

def first : Fibre → Bool → ℝ
  | complex => latitudeThreeB
  | mixed => latitudeFourB
  | albert => latitudeEightB

def second : Fibre → Bool → ℝ
  | complex => latitudeThreeD
  | mixed => latitudeFourD
  | albert => latitudeEightD

def cost : Fibre → Bool → ℝ
  | complex => latitudeThree
  | mixed => latitudeFour
  | albert => latitudeEight

def position (i : Fibre) (b : Bool) : ℝ :=
  i.cost b + match i with
    | mixed => 19
    | _ => 0

def total : Fibre → Bool → ℝ
  | complex => complexThree
  | mixed => realThree
  | albert => albertThree

theorem total_eq (i : Fibre) (b : Bool) :
    i.total b = symmetricThree b + 3*(18+i.position b) := by
  cases i <;> simp [total,position,cost,complexThree,realThree,albertThree]

end Fibre

def DirectionTest (i : Fibre) (b : Bool) (f : X → ℝ) (e : ℝ) : Prop :=
  ∀ x, ∃ z r, Step f x z (i.first b) (chord i.angle (i.first b)) (scalar b) e ∧
    Step f z r (i.second b) (chord i.angle (i.second b)) (scalar b) e ∧
    Grouped f e i.directions i.joins r

theorem direction_bound {i : Fibre} {b : Bool} (he : 0 ≤ e) (hb : ∀ x, |f x| ≤ B)
    (test : DirectionTest i b f e) (x : X) : |f x| ≤ i.cost b * e := by
  letI : Nonempty X := ⟨x⟩
  obtain ⟨M,hm⟩ := peak_exists hb
  have t : TwoAngles f i.angle (i.first b) (i.second b)
      (18*(i.directions:ℝ)+i.joins) (scalar b) e := by
    intro y
    obtain ⟨z,r,s,u,a⟩ := test y
    exact ⟨z,r,s,u,a.bound⟩
  apply (hm.up x).trans
  cases i
  · apply latitudeThree_peak b he hm
    norm_num [Fibre.angle,Fibre.first,Fibre.second,Fibre.directions,Fibre.joins] at t ⊢
    exact t
  · apply latitudeFour_peak b he hm
    norm_num [Fibre.angle,Fibre.first,Fibre.second,Fibre.directions,Fibre.joins] at t ⊢
    exact t
  · apply latitudeEight_peak b he hm
    norm_num [Fibre.angle,Fibre.first,Fibre.second,Fibre.directions,Fibre.joins] at t ⊢
    exact t

/-- On the mixed real algebra, the real part is reattached once. -/
def Position (i : Fibre) (b : Bool) (p e : ℝ) (X : Type*) : Prop :=
  ∃ (f : X → ℝ) (B : ℝ) (x : X), (∀ y, |f y| ≤ B) ∧ DirectionTest i b f e ∧
    match i with
    | .mixed => ∃ r, |r| ≤ 18*e ∧ |p-f x-r| ≤ e
    | _ => p = f x

theorem Position.bound {i : Fibre} {b : Bool} {p : ℝ} (he : 0 ≤ e)
    (h : Position i b p e X) : |p| ≤ i.position b * e := by
  obtain ⟨g,C,x,hg,t,j⟩ := h
  have u := direction_bound he hg t x
  cases i with
  | complex => simpa [Fibre.position,show p = g x from j] using u
  | albert => simpa [Fibre.position,show p = g x from j] using u
  | mixed =>
    obtain ⟨r,a,c⟩ := j
    change |p| ≤ (Fibre.mixed.cost b + 19)*e
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp a,abs_le.mp c,abs_le.mp u]

variable {W Y Z I T : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Spectrum W} {A : Spectrum Y} {D : Spectrum Z} {C : TightField.Basis S A I}
  {m : W → ℝ} {good : W → W → Prop}

theorem three_fit [Fintype I] (i : Fibre) (b : Bool) (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (fixed : ∀ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e →
      ∀ u v, good u v → Position i b (TightField.Odd (Fields.residual m φ) (u,v)) e X)
    (M : ∀ x, S.proj x → Chart C D good x T)
    (steps : ∀ x hx (ψ : W →L[ℝ] ℝ), Calibrated (M x hx).basis (Fields.residual m ψ) e →
      SharedField.RankTest (M x hx).basis (M x hx).lines b (Fields.residual m ψ) e) :
    ∃ φ : W →L[ℝ] ℝ, Fits S m φ (i.total b * e) := by
  rw [Fibre.total_eq]
  exact fit b hr o d (fun φ k u v h => (fixed φ k u v h).bound d.error_nonneg) M steps

end EMG.SharedThree
