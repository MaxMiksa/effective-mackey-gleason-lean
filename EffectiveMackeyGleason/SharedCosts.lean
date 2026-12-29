import EffectiveMackeyGleason.Constants

/-! Local constants for bounded data. The Boolean argument selects Borel data when true. -/
noncomputable section
namespace EMG.SharedCosts

def scalar (b : Bool) : ℝ := if b then 4 else 19
def rank (b : Bool) : ℝ := if b then 540 else 1024
def complexOdd (b : Bool) : ℝ := if b then 209 else 510
def realOdd (b : Bool) : ℝ := if b then 343 else rank b
def latitudeThree (b : Bool) : ℝ := if b then 169 else 465
def latitudeFour (b : Bool) : ℝ := if b then 308 else 708
def latitudeEight (b : Bool) : ℝ := if b then 768 else 1552

def complexD (b : Bool) : ℝ := 5 + 2*(complexOdd b + 30)
def realD (b : Bool) : ℝ := 5 + 2*(realOdd b + 30)
def symmetricThree (b : Bool) : ℝ := 2*rank b + 31
def complexThree (b : Bool) : ℝ := symmetricThree b + 3*(18 + latitudeThree b)
def realThree (b : Bool) : ℝ := symmetricThree b + 3*(18 + (latitudeFour b + 19))
def albertThree (b : Bool) : ℝ := symmetricThree b + 3*(18 + latitudeEight b)
def four (b : ℝ) : ℝ := 12*b + 30 + 29

theorem unrestricted :
    complexD false = 1085 ∧ realD false = 2113 ∧ complexThree false = 3528 ∧
    realThree false = 4314 ∧ albertThree false = 6789 := by
  norm_num [complexD,realD,complexThree,realThree,albertThree,complexOdd,realOdd,
    symmetricThree,rank,latitudeThree,latitudeFour,latitudeEight]

theorem borel :
    complexD true = 483 ∧ realD true = 751 ∧ complexThree true = 1672 ∧
    realThree true = 2146 ∧ albertThree true = 3469 := by
  norm_num [complexD,realD,complexThree,realThree,albertThree,complexOdd,realOdd,
    symmetricThree,rank,latitudeThree,latitudeFour,latitudeEight]

theorem low_orders :
    four 147 = 1823 ∧ realThree false + four 147 + 1 = 6138 ∧
      realThree true + four 147 + 1 = 3970 := by
  rw [unrestricted.2.2.2.1,borel.2.2.2.1]
  norm_num [four]

end EMG.SharedCosts
