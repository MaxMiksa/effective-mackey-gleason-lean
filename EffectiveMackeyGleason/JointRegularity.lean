import EffectiveMackeyGleason.JointDual

/-! A uniform modulus of continuity for the entire family of potentials. -/

open Set
noncomputable section
namespace EffectiveMackeyGleason.Joint

theorem value_range (g j : ℕ) : (value g j:ℝ) ≤ 536870912 := by
  exact_mod_cast (Nat.mod_lt (Nat.shiftRight g (Nat.mul 29 j)) (by decide : 0 < 536870912)).le

theorem value_gap (g j k : ℕ) : |(value g j:ℝ) - value g k| ≤ 536870912 := by
  exact abs_sub_le_iff.mpr ⟨by linarith [value_range g j, Nat.cast_nonneg (α := ℝ) (value g k)],
    by linarith [value_range g k, Nat.cast_nonneg (α := ℝ) (value g j)]⟩

theorem cell_gap (g j : ℕ) {x y : ℝ} (hx : (j:ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ j+1) :
    |interp g x - interp g y| ≤ 536870912*(y-x) := by
  have cell (w : ℝ) (h : (j:ℝ) ≤ w) (h' : w ≤ j+1) :
      interp g w = mix (w-j) (value g j) (value g (j+1)) := by
    simpa only [add_sub_cancel] using closed_cell g j (sub_nonneg.mpr h) (by linarith)
  rw [cell x hx (by linarith), cell y (by linarith) hy]
  unfold mix
  rw [show (1-(x-j))*(value g j:ℝ)+(x-j)*value g (j+1) -
      ((1-(y-j))*(value g j:ℝ)+(y-j)*value g (j+1)) =
      ((value g j:ℝ)-value g (j+1))*(y-x) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact mul_le_mul_of_nonneg_right (value_gap _ _ _) (sub_nonneg.mpr hxy)

theorem interp_integer (g j : ℕ) : interp g j = value g j := by
  simpa only [add_zero, mix_zero] using closed_cell g j le_rfl zero_le_one

theorem interp_gap (g : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |interp g x - interp g y| ≤ 536870912*(y-x) := by
  let j := ⌊x⌋₊
  let k := ⌊y⌋₊
  have hj : (j:ℝ) ≤ x := Nat.floor_le hx
  have hk : (k:ℝ) ≤ y := Nat.floor_le (hx.trans hxy)
  have hj' : x < j+1 := Nat.lt_floor_add_one x
  have hk' : y < k+1 := Nat.lt_floor_add_one y
  by_cases he : y ≤ j+1
  · exact cell_gap g j hj hxy he
  have hjk : j+1 ≤ k := by
    exact Nat.le_floor (by push_cast; linarith)
  have mid : |interp g (↑(j+1:ℕ)) - interp g k| ≤ 536870912*((k:ℝ)-↑(j+1:ℕ)) := by
    rw [interp_integer, interp_integer]
    rcases hjk.eq_or_lt with e | e
    · rw [e]
      simp
    · have h : (↑(j+1:ℕ):ℝ)+1 ≤ k := by exact_mod_cast e
      linarith [value_gap g (j+1) k]
  have left := cell_gap g j hj (y := ↑(j+1:ℕ)) (by push_cast; linarith) (by push_cast; exact le_rfl)
  have right := cell_gap g k le_rfl hk hk'.le
  linarith [abs_sub_le (interp g x) (interp g ↑(j+1:ℕ)) (interp g y),
    abs_sub_le (interp g ↑(j+1:ℕ)) (interp g k) (interp g y)]

theorem potential_gap (g : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |potential g x - potential g y| ≤ 1024*|x-y| := by
  unfold potential
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 268435456)]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [interp_gap g (x := 512*x) (y := 512*y) (by linarith) (by linarith)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    linarith [interp_gap g (x := 512*y) (y := 512*x) (by linarith) (by linarith)]

theorem potential_continuous (g : ℕ) : ContinuousOn (potential g) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε/1024, by positivity, ?_⟩
  intro y hy e
  rw [Real.dist_eq] at e ⊢
  linarith [potential_gap g hy hx]

end EffectiveMackeyGleason.Joint
