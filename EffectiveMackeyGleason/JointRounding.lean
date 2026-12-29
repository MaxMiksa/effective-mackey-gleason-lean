import EffectiveMackeyGleason.JointCertificates

/-! Nonnegative differences at both ends of each of the chosen segments.
In particular, truncated subtraction in the bound loses no information. -/

namespace EffectiveMackeyGleason.Joint

def start (g i a : ℕ) := Nat.add (intercept g i (Nat.div i 2))
  (Nat.mul (Nat.mod i 2) (Nat.div a 2))

def deficit (g i a : ℕ) := Nat.sub (penalty i a) (start g i a)

def segmentDeficit (g d i : ℕ) :=
  let a := Nat.mul 8192 (price d i)
  Nat.add (deficit g i a) (deficit g (Nat.add i 1) a)

def ExactRounding (g d : ℕ) : Prop :=
  ∀ i < 512, ∀ j, i ≤ j → j ≤ i+1 →
    let a := 8192 * price d i
    let b := bound g j (price d i)
    penalty j a ≤ gross g j a ∧ gross g j a ≤ penalty j a + 2*b ∧
    penalty j a + 2*b ≤ gross g j a + 1

theorem exact_of_deficit {g d : ℕ} (e : accumulate (segmentDeficit g d) 512 = 0) :
    ExactRounding g d := by
  intro i hi j hj hj'
  have hh := accumulate_zero e i hi
  change deficit g i (8192*price d i) + deficit g (i+1) (8192*price d i) = 0 at hh
  have hd : deficit g j (8192*price d i) = 0 := by
    rcases (show j = i ∨ j = i+1 by omega) with rfl | rfl <;> omega
  let a := 8192*price d i
  change penalty j a - start g j a = 0 at hd
  change penalty j a ≤ gross g j a ∧ gross g j a ≤ penalty j a +
      2*((gross g j a - penalty j a + 1)/2) ∧
      penalty j a + 2*((gross g j a - penalty j a + 1)/2) ≤ gross g j a + 1
  have hs : start g j a ≤ gross g j a := Nat.le_add_right _ _
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rounding1 : ExactRounding grid0 prices1 :=
  exact_of_deficit (Eq.refl 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rounding2 : ExactRounding grid1 prices2 :=
  exact_of_deficit (Eq.refl 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rounding3 : ExactRounding grid2 prices3 :=
  exact_of_deficit (Eq.refl 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rounding4 : ExactRounding grid3 prices4 :=
  exact_of_deficit (Eq.refl 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rounding5 : ExactRounding grid4 prices5 :=
  exact_of_deficit (Eq.refl 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rounding6 : ExactRounding grid5 prices6 :=
  exact_of_deficit (Eq.refl 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rounding7 : ExactRounding grid6 prices7 :=
  exact_of_deficit (Eq.refl 0)

end EffectiveMackeyGleason.Joint
