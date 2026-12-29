import EffectiveMackeyGleason.FineLink
import EffectiveMackeyGleason.TerminalMix
import EffectiveMackeyGleason.Cascade
import EffectiveMackeyGleason.FinalCosts

noncomputable section
namespace EMG.Cascade
open EffectiveMackeyGleason Mirror TerminalMix Final

inductive Route where
  | seven | pureLarge | joint
  deriving DecidableEq
open Route

def depth : Route → ℕ
  | seven => 7
  | pureLarge => 1
  | joint => 4

def rows : Route → ℕ
  | joint => 6
  | _ => 4

def rate : Route → ℕ → ℝ
  | seven, j => if j < 5 then mirror else if j = 5 then mixed else 1
  | pureLarge, _ => 1-alpha
  | joint, j => if j < 3 then 1 else 1-3*(14/15)^2/16

def shape : Route → ℕ → ℝ → ℝ
  | seven, j => if j < 6 then h else if j = 6 then profile alpha else profile 0
  | pureLarge, j => if j = 0 then fun _ => 1/2 else profile 0
  | joint, j => if j < 4 then fun _ => 1/2 else profile 0

def divisor : Route → ℕ
  | joint => 15
  | _ => 128

theorem range_rate (b : Route) (j : ℕ) : rate b j ∈ Set.Icc (0:ℝ) 1 := by
  cases b <;> simp only [rate] <;> (try split_ifs) <;>
    norm_num [Set.mem_Icc,mirror,mixed,alpha]

theorem seven_factor : product (rate seven) (depth seven) = loss 7 := by
  norm_num [depth,product,rate,loss,mirror,mixed]

theorem joint_factor : product (rate joint) (depth joint) = 1-3*(14/15)^2/16 := by
  norm_num [depth,product,rate]

theorem pure_factor : product (rate pureLarge) (depth pureLarge) = 1-alpha := by
  norm_num [depth,product,rate]

theorem discount (b : Route) : product (rate b) (depth b) < 1 := by
  cases b
  · rw [seven_factor]; exact contractions.2.1
  · rw [pure_factor]; exact absorption_strict.1
  · rw [joint_factor]; exact absorption_strict.2

theorem shape_start (b : Route) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    shape b 0 r ≤ 1/2 := by
  cases b
  · exact h_le_half hr
  · exact le_rfl
  · exact le_rfl

theorem shape_end (b : Route) (r : ℝ) : shape b (depth b) r = 2*r*(1-r) := by
  cases b <;> norm_num [shape,depth,profile,TerminalMix.step,y] <;> ring

variable {J : Type*} [Fintype J] {m : ℕ} {w : J → ℝ} {r : ℝ}

/-- Joint elimination acts only on the small coordinates before its last
cut, so that no large-corner trace estimate is needed there. -/
def Law (b : Route) (j m : ℕ) (w : J → ℝ) (r : ℝ) (next : J → ℝ) : Prop :=
  (b = joint ∧ j < 3 ∧ ∀ i, next i = 1/2) ∨
  ∃ (q : J → ℝ) (A L : J → ℝ → ℝ),
    (∀ i, Tails r (A i) (L i)) ∧
    (∀ i, moment r (A i) = (r*(1-r)-q i)/2) ∧
    (∑ i, w i*q i ≤ r*(1-r)/divisor b + 1/(4*(m:ℝ)^3)) ∧
    ∀ i, next i = grid m (shape b (j+1)) (A i)

theorem average (b : Route) {j : ℕ} (hj : j < depth b)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hm : 0 < m)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {next : J → ℝ} (law : Law b j m w r next) :
    ∑ i, w i * next i ≤ rate b j * shape b j r + 2/(m:ℝ) := by
  have hm' : 1/(m:ℝ) ≤ 2/(m:ℝ) := by gcongr; norm_num
  rcases law with ⟨rfl,hj',hn⟩|⟨q,A,L,tails,mom,cap,eq⟩
  · simp only [hn,← Finset.sum_mul,hs,rate,shape,if_pos hj',if_pos (show j < 4 by omega)]
    exact le_add_of_nonneg_right (by positivity)
  simp only [eq]
  cases b with
  | seven =>
    change j < 7 at hj
    simp only [divisor,Nat.cast_ofNat] at cap
    by_cases h5 : j < 5
    · simp only [shape,rate,if_pos h5,if_pos (show j < 6 by omega),
        if_pos (show j+1 < 6 by omega)]
      exact FineMirror.sampled_contraction_verified hr hm w q hw hs A L tails mom cap
    rcases (show j = 5 ∨ j = 6 by omega) with rfl|rfl
    · exact (penultimate hr hm w q hw hs A L tails mom cap).trans (add_le_add le_rfl hm')
    · change _ ≤ 1 * profile alpha r + _
      rw [one_mul]
      exact (last hr hm w q hw hs A L tails mom cap).trans (add_le_add le_rfl hm')
  | pureLarge =>
    simp only [divisor,Nat.cast_ofNat] at cap
    have : j = 0 := by change j < 1 at hj; omega
    subst j
    change _ ≤ (1-alpha) * (1/2) + _
    rw [← mul_div_assoc,mul_one]
    exact (pure_absorption hr hm w q hw hs A L tails mom cap).trans (add_le_add le_rfl hm')
  | joint =>
    change j < 4 at hj
    simp only [divisor,Nat.cast_ofNat] at cap
    by_cases h3 : j < 3
    · have c (i : J) : grid m (shape joint (j+1)) (A i) = 1/2 := by
        simp [grid,shape,show j+1 < 4 by omega]
        field_simp
        ring
      simp only [c,← Finset.sum_mul,hs]
      simp only [rate,shape,if_pos h3,if_pos hj]
      exact le_add_of_nonneg_right (by positivity)
    have : j = 3 := by omega
    subst j
    change _ ≤ (1-3*(14/15)^2/16) * (1/2) + _
    rw [← mul_div_assoc,mul_one]
    exact (joint_absorption hr hm w q hw hs A L tails mom cap).trans (add_le_add le_rfl hm')

end EMG.Cascade
