import EffectiveMackeyGleason.SharedCosts
import EffectiveMackeyGleason.TightField

/-! Two-step absorption at fixed angles; the noise may vanish. -/
noncomputable section
namespace EMG.SharedAngles
open Real SharedCosts
open TightField (anchorFee)
open SharpField (Peak TwoAngles PlaneTest chord two_angles plane_test absorb)

variable {X : Type*} {f g : X → ℝ} {e M N : ℝ}

theorem cover {a m : ℝ} (hm : 0 < m) (h : (2*a^2-1)^2*m < 1) :
    2*a^2-1 < 1/√m := by
  rw [lt_div_iff₀ (by positivity)]
  have ht : ((2*a^2-1)*√m)^2 < 1 := by rw [mul_pow,sq_sqrt hm.le]; exact h
  nlinarith

theorem covers : 2*(0.888073:ℝ)^2-1 < 1/√3 ∧ 2*(0.866025:ℝ)^2-1 < 1/√4 ∧
    2*(0.822663:ℝ)^2-1 < 1/√8 := by
  refine ⟨cover ?_ ?_,cover ?_ ?_,cover ?_ ?_⟩ <;> norm_num

theorem excluded_angle : 1/√8 < 2*(0.823:ℝ)^2-1 := by
  rw [div_lt_iff₀ (by positivity)]
  have h : 1 < ((2*(0.823:ℝ)^2-1)*√8)^2 := by
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
    norm_num
  nlinarith [sqrt_nonneg (8:ℝ)]

def rankB (b : Bool) : ℝ := if b then 0.281 else 0.391
def rankD (b : Bool) : ℝ := if b then 0.684 else 0.751

theorem rank_peak (b : Bool) (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.886 (rankB b) (rankD b) (anchorFee (scalar b)) (scalar b) e) :
    M ≤ rank b * e := by
  cases b
  · apply two_angles (u := 0.678254378) (v := 0.482937885) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [rankB,rankD,scalar,rank,anchorFee]
  · apply two_angles (u := 0.762252583) (v := 0.505774654) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [rankB,rankD,scalar,rank,anchorFee]

def complexOddB (b : Bool) : ℝ := if b then 0.4 else 0.49
def complexOddD (b : Bool) : ℝ := if b then 0.75 else 0.82

theorem complexOdd_peak (b : Bool) (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.888073 (complexOddB b) (complexOddD b) 56 (scalar b) e) :
    M ≤ complexOdd b * e := by
  cases b
  · apply two_angles (u := 0.608102344) (v := 0.464715268) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [complexOddB,complexOddD,scalar,complexOdd]
  · apply two_angles (u := 0.670478636) (v := 0.479990105) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [complexOddB,complexOddD,scalar,complexOdd]

def latitudeThreeB (b : Bool) : ℝ := if b then 0.427 else 0.505
def latitudeThreeD (b : Bool) : ℝ := if b then 0.773 else 0.834

theorem latitudeThree_peak (b : Bool) (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.888073 (latitudeThreeB b) (latitudeThreeD b) 38 (scalar b) e) :
    M ≤ latitudeThree b * e := by
  cases b
  · apply two_angles (u := 0.598390567) (v := 0.462871728) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [latitudeThreeB,latitudeThreeD,scalar,latitudeThree]
  · apply two_angles (u := 0.651087290) (v := 0.473886213) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [latitudeThreeB,latitudeThreeD,scalar,latitudeThree]

def latitudeFourB (b : Bool) : ℝ := if b then 0.331 else 0.426
def latitudeFourD (b : Bool) : ℝ := if b then 0.734 else 0.801

theorem latitudeFour_peak (b : Bool) (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.866025 (latitudeFourB b) (latitudeFourD b) 76 (scalar b) e) :
    M ≤ latitudeFour b * e := by
  cases b
  · apply two_angles (u := 0.666050074) (v := 0.504211216) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [latitudeFourB,latitudeFourD,scalar,latitudeFour]
  · apply two_angles (u := 0.732292599) (v := 0.517137603) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [latitudeFourB,latitudeFourD,scalar,latitudeFour]

def latitudeEightB (b : Bool) : ℝ := if b then 0.211 else 0.298
def latitudeEightD (b : Bool) : ℝ := if b then 0.706 else 0.761

theorem latitudeEight_peak (b : Bool) (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.822663 (latitudeEightB b) (latitudeEightD b) 151 (scalar b) e) :
    M ≤ latitudeEight b * e := by
  cases b
  · apply two_angles (u := 0.773625783) (v := 0.571863545) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [latitudeEightB,latitudeEightD,scalar,latitudeEight]
  · apply two_angles (u := 0.835079167) (v := 0.580375606) hm h he <;>
      (try rw [chord,sqrt_le_iff]) <;>
      norm_num [latitudeEightB,latitudeEightD,scalar,latitudeEight]

theorem reflected_peak (he : 0 ≤ e) (hm : Peak f M) (hn : Peak g N)
    (h : PlaneTest f 0.61803 0.32 18 4 e)
    (j : PlaneTest g 0.61803 0.32 18 4 e) :
    M + N ≤ realOdd true * e := by
  have one : ∀ {F : X → ℝ} {L : ℝ}, Peak F L → PlaneTest F 0.61803 0.32 18 4 e →
      L ≤ (343/2)*e := by
    intro F L hl ht
    have est := plane_test (u := 0.840750142) hl ht he (by norm_num) (by norm_num)
      (by rw [chord,sqrt_le_iff]; norm_num) (by norm_num [SharpField.weight]) (by norm_num [SharpField.weight])
    apply absorb he _ _ est <;> norm_num [SharpField.weight]
  norm_num [realOdd]
  linarith [one hm h,one hn j]

end EMG.SharedAngles
