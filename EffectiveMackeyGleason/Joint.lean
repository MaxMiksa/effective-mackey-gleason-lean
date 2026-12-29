import EffectiveMackeyGleason.JointMoment
import EffectiveMackeyGleason.JointRounding

/-! Seven backward steps. The allowance is carried unchanged by every
probability average; it is not charged anew at each step. -/

noncomputable section
namespace EffectiveMackeyGleason.Joint

def grid : ℕ → ℕ
  | 0 => grid0
  | 1 => grid1
  | 2 => grid2
  | 3 => grid3
  | 4 => grid4
  | 5 => grid5
  | 6 => grid6
  | _ => grid7

theorem grid_step (n : ℕ) (hn : n < 7) :
    ∃ d v p, Certified (grid n) d v (grid (n+1)) p ∧ ExactRounding (grid n) d := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,stage1,rounding1⟩
  · exact ⟨_,_,_,stage2,rounding2⟩
  · exact ⟨_,_,_,stage3,rounding3⟩
  · exact ⟨_,_,_,stage4,rounding4⟩
  · exact ⟨_,_,_,stage5,rounding5⟩
  · exact ⟨_,_,_,stage6,rounding6⟩
  · exact ⟨_,_,_,stage7,rounding7⟩

theorem potential_nonneg (g : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ potential g r := by
  have hl := Nat.floor_le (show 0 ≤ 512*r by positivity)
  have hu := Nat.lt_floor_add_one (512*r)
  unfold potential interp mix
  apply div_nonneg _ (by norm_num)
  exact add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg _))

theorem grid_reflect (n : ℕ) (hn : n ≤ 7) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    potential (grid n) (1-r) = potential (grid n) r := by
  cases n with
  | succ n =>
    obtain ⟨_,_,_,s,_⟩ := grid_step n hn
    exact s.reflect hr hr'
  | zero =>
    have hs (j : ℕ) (hj : j ≤ 512) : value grid0 (512-j) = value grid0 j := by
      rw [initial_grid _ (by omega), initial_grid j hj, Nat.sub_sub_self hj]
      ring
    obtain ⟨j,x,hj,hx,hx',e⟩ := cell_partition (n := 512) (by decide) (y := 512*r)
      (by linarith) (by norm_num; linarith)
    have he : 512*(1-r) = (↑(512-(j+1) : ℕ):ℝ)+(1-x) := by
      rw [Nat.cast_sub hj]
      push_cast
      linarith
    unfold potential
    rw [grid, he, e, closed_cell _ _ (sub_nonneg.mpr hx') (by linarith), closed_cell _ _ hx hx',
      show 512-(j+1)+1 = 512-j by omega, hs (j+1) hj, hs j (by omega)]
    unfold mix
    ring

theorem grid_mean_le (n : ℕ) (hn : n < 7)
    {J : Type*} [Fintype J] (w mean moment : J → ℝ)
    {r δ η : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hδ : 0 ≤ δ)
    (hm : (20/41)*r*(1-r) - δ ≤ ∑ j, w j * moment j)
    (hb : ∀ T : ℝ, 0 ≤ T → T ≤ 8 → ∀ j,
      mean j + T * moment j ≤
        (∫ u in (0:ℝ)..1, maximum (grid n) r T u) + η) :
    ∑ j, w j * mean j ≤ potential (grid (n+1)) r + (8*δ + η) := by
  obtain ⟨_,_,_,s,_⟩ := grid_step n hn
  exact s.mean_le w mean moment hr hr' hw hs hδ hm hb

end EffectiveMackeyGleason.Joint
