import EffectiveMackeyGleason.JointIncrement

/-! The sum of all positive increments dominates every prefix sum,
without any hypothesis on second differences. -/

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.Joint

def hinge (g i a j : ℕ) (u : ℝ) : ℝ :=
  max (2*(a:ℝ)*u - ((intercept g i (j+1):ℝ) - intercept g i j)) 0

def line (g i a j : ℕ) (u : ℝ) : ℝ :=
  (intercept g i j:ℝ) + ((i:ℝ)-2*j)*a*u

def roof (g i a : ℕ) (u : ℝ) : ℝ :=
  line g i a (i/2) u + ∑ j ∈ range (i/2), hinge g i a j u

theorem line_bound (g i a : ℕ) (u : ℝ) {j n : ℕ} (hj : j ≤ n) :
    line g i a j u ≤ line g i a n u + ∑ k ∈ range n, hinge g i a k u := by
  induction n with
  | zero =>
    rw [show j = 0 by omega]
    simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hj with e | e
    · subst j
      exact le_add_of_nonneg_right (sum_nonneg fun k _ => le_max_right _ _)
    rw [sum_range_succ]
    have he : line g i a n u ≤ line g i a (n+1) u + hinge g i a n u := by
      unfold line hinge
      push_cast
      linarith [le_max_left (2*(a:ℝ)*u - ((intercept g i (n+1):ℝ) - intercept g i n)) 0]
    linarith [ih (by omega)]

theorem vertex (g a j k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (value g j:ℝ) + value g k + ((k:ℝ)-j)*a*u ≤ roof g (j+k) a u := by
  unfold roof
  rcases le_total j k with e | e
  · apply le_trans _ (line_bound g (j+k) a u (j := j) (by omega))
    simp only [line, intercept, Nat.add_eq, Nat.sub_eq, Nat.add_sub_cancel_left]
    push_cast
    exact le_of_eq (by ring)
  · apply le_trans _ (line_bound g (j+k) a u (j := k) (by omega))
    simp only [line, intercept, Nat.add_eq, Nat.sub_eq, Nat.add_sub_cancel]
    push_cast
    have h : (k:ℝ) ≤ j := by exact_mod_cast e
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α := ℝ) a)) hu]

theorem continuous_roof (g i a : ℕ) : Continuous (roof g i a) := by
  unfold roof line hinge
  exact Continuous.add (by fun_prop) (continuous_finset_sum _ fun _ _ => by fun_prop)

theorem accumulate_sum (f : ℕ → ℕ) (n : ℕ) :
    accumulate f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, Nat.add_eq, ih, sum_range_succ]

theorem roof_integral (g i t : ℕ) (ht : 0 < t) :
    (∫ u in (0:ℝ)..1, roof g i (8192*t) u) ≤ gross g i (8192*t) := by
  let a := 8192*t
  have ha : 0 < a := by unfold a; omega
  have hc (j : ℕ) : Continuous (hinge g i a j) := by unfold hinge; fun_prop
  have hs : Continuous (fun u => ∑ j ∈ range (i/2), hinge g i a j u) :=
    continuous_finset_sum _ fun j _ => hc j
  have hl : Continuous (line g i a (i/2)) := by unfold line; fun_prop
  change (∫ u in (0:ℝ)..1, roof g i a u) ≤ gross g i a
  unfold roof
  rw [integral_add (hl.intervalIntegrable 0 1) (hs.intervalIntegrable 0 1),
    integral_finset_sum (fun j _ => (hc j).intervalIntegrable 0 1)]
  change _ ≤ ((intercept g i (i/2) + i%2*(a/2) + accumulate (gain g i a) (i/2) : ℕ) : ℝ)
  rw [accumulate_sum]
  push_cast
  apply add_le_add
  · unfold line
    rw [integral_add intervalIntegrable_const
        ((continuous_const.mul continuous_id').intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
    have hh : (i:ℝ) = ↑(i%2) + 2*(↑(i/2 : ℕ):ℝ) := by
      exact_mod_cast (Nat.mod_add_div i 2).symm
    have he : (a:ℝ) = 2*(↑(a/2 : ℕ):ℝ) := by
      exact_mod_cast (show a = 2*(a/2) by unfold a; omega)
    rw [hh, he]
    exact le_of_eq (by ring)
  · exact sum_le_sum fun j _ => increment_bound ha _ _

end EffectiveMackeyGleason.Joint
