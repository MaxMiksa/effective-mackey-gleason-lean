import EffectiveMackeyGleason.Sync
import EffectiveMackeyGleason.Penalty

noncomputable section
namespace EMG.Sharp
open Sync Penalty

inductive Case where
  | complexFree | complexBorel | realFree | realBorel
  deriving DecidableEq

open Case

structure Invoice where
  small : ℝ
  full : ℝ
  pair : ℝ
  row : ℝ
  low : ℝ
  finite : ℝ
  infinite : ℝ
  global : ℝ
  spectral : ℝ

def bill : Case → Invoice
  | complexFree => ⟨3177,87401,6359,6907,597201,5741523,424554,6763322,54106576⟩
  | complexBorel => ⟨371,8599,747,517,82937,509183,34345,626509,5012072⟩
  | realFree => ⟨9375,21173,18755,7497,962841,7821062,567483,9351430,74811440⟩
  | realBorel => ⟨616,3019,1237,550,113533,598167,40509,752253,6018024⟩

def realVersion : Case → Case
  | complexFree | realFree => realFree
  | complexBorel | realBorel => realBorel

def single : Case → ℝ
  | complexFree => 2*(bill complexFree).small
  | complexBorel => 2*(bill complexBorel).small
  | realFree => 2*(bill realFree).small+10*(bill complexFree).small+6*41
  | realBorel => 2*(bill realBorel).small+10*(bill complexBorel).small+6*41

def large (i : Case) := 16.38710*(bill i).row
def little (i : Case) := 3*single i + 12*(bill (realVersion i)).full
def odd (i : Case) (k B : ℝ) := k*(2*(4+(bill i).small)+B/2)
def step (i : Case) := odd i 3 (large i)+2*(bill i).pair
def pin (i : Case) := Penalty.terminal (bill i).pair (odd i 3 (large i))
def fraction := c * ratio^15
def numerator (i : Case) := 15*step i+2*pin i+2*41+3+82*fraction
def proper (i : Case) := 5*(bill i).pair+2*(2*odd i 1 (large i)+1)+
    (6*41+8*(bill i).row+2*large i)/2
def minor (i : Case) := 2*(odd i 2 (little i)+2*(bill i).pair)+41

theorem row_multiplier (i : Case) {κ q : ℝ} (hk : 0 ≤ κ) (h : κ ≤ 16.38710)
    (hu : q ≤ (bill i).row) : κ*q ≤ large i := by
  have u : 0 ≤ (bill i).row := by cases i <;> norm_num [bill]
  exact (mul_le_mul_of_nonneg_left hu hk).trans (mul_le_mul_of_nonneg_right h u)

theorem pair_price (i : Case) : 5+2*(bill i).small = (bill i).pair := by
  cases i <;> norm_num [bill]

theorem low_price (i : Case) :
    (bill i).low - 1 < minor i ∧ minor i ≤ (bill i).low := by
  cases i <;> norm_num [minor,odd,little,single,bill,realVersion]

theorem proper_price (i : Case) :
    (bill i).infinite - 1 < proper i ∧ proper i ≤ (bill i).infinite := by
  cases i <;> norm_num [proper,odd,large,bill]

theorem discount : 0 < fraction ∧ fraction < 1 ∧ 1 < c*ratio^5 := by
  norm_num [fraction,c,ratio]

theorem finite_price (i : Case) :
    (1-fraction)*((bill i).finite-1) < numerator i ∧
    numerator i ≤ (1-fraction)*(bill i).finite := by
  cases i <;> norm_num [numerator,step,pin,Penalty.terminal,base_value,fraction,ratio,c,odd,large,bill]

theorem total_price (i : Case) :
    41+(bill i).low+(bill i).finite+(bill i).infinite+3 = (bill i).global ∧
    8*(bill i).global = (bill i).spectral := by
  cases i <;> norm_num [bill]

theorem prices_nonneg (i : Case) :
    0 ≤ step i ∧ 0 ≤ pin i ∧ 0 ≤ odd i 2 (little i)+2*(bill i).pair := by
  cases i <;> norm_num [step,pin,Penalty.terminal,base_value,odd,large,little,single,realVersion,bill]

theorem absorb (i : Case) {d ε : ℝ} (he : 0 ≤ ε)
    (h : d ≤ 15*step i*ε+fraction*(2*d+164*ε)/2+(2*pin i+2*41+3)*ε) :
    d ≤ (bill i).finite*ε := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr discount.2.1)
  have u := mul_le_mul_of_nonneg_right (finite_price i).2 he
  unfold numerator at u
  linarith only [u,h]

theorem split_price {v D B t : ℝ} (e : 0 ≤ t) (j : Case)
    (hd : D ≤ (bill j).small) (hb : B ≤ large j) (h : v ≤ 3*(2*(4+D)+B/2)*t) :
    v ≤ odd j 3 (large j)*t :=
  h.trans (mul_le_mul_of_nonneg_right (by unfold odd; linarith) e)

end EMG.Sharp
