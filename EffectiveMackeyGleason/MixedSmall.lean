import EffectiveMackeyGleason.MixedWeights

noncomputable section
namespace EMG.TightCharge.Pairing
open Finset

theorem scaled_choose (N d : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hd : (d : ℝ) ≤ N*x) : 1 ≤ (N.choose d : ℝ) * x^d := by
  induction d generalizing N with
  | zero => simp
  | succ d ih =>
    cases N with
    | zero => simp at hd; linarith [Nat.cast_nonneg (α := ℝ) d]
    | succ N =>
      push_cast at hd
      have hp := ih N (by nlinarith)
      have eq := Nat.succ_mul_choose_eq N d
      have hc : ((N : ℝ)+1) * N.choose d = ((N+1).choose (d+1) : ℝ) * (d+1) := by
        exact_mod_cast eq
      apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ)+1 by positivity)
      calc
        _ ≤ ((N : ℝ)+1)*x * ((N.choose d : ℝ)*x^d) := by
          rw [one_mul]
          exact hd.trans (le_mul_of_one_le_right (by positivity) hp)
        _ = ((N : ℝ)+1) * N.choose d * x^(d+1) := by ring
        _ = _ := by rw [hc]; ring

theorem small_cut (n d j : ℕ) (hj : 0 < j) (hn : j ≤ n)
    (hd : 5*j ≤ d) (he : d ≤ 7*j) :
    (#(failures n d j) : ℝ) ≤ ((12*n).choose d : ℝ) *
      (Real.exp (18*j) * ((j : ℝ)/n)^(2*j)) := by
  have hn' : 0 < n := by omega
  let x : ℝ := (j : ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hn)
  have heq : x * n = j := div_mul_cancel₀ _ (by positivity)
  let z := Real.sqrt x
  have hz : 0 < z := Real.sqrt_pos.mpr hx
  have hs : z^2 = x := Real.sq_sqrt hx.le
  have hzu : z ≤ 1 := by nlinarith
  have hc := scaled_choose (12*n) d hx.le hu (by
    push_cast
    have h : (d : ℝ) ≤ 7*j := by exact_mod_cast he
    nlinarith)
  have hb : (1 + 2*z*z + z^2)^(6*n) ≤ Real.exp (18*j) := by
    calc
      _ ≤ (Real.exp (3*x))^(6*n) := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [Real.add_one_le_exp (3*x)]
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        nlinarith
  have hp : x^d ≤ x^(2*j) * (z^d * z^(j-1)) := by
    rw [← hs, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hz.le hzu (by omega)
  apply le_of_mul_le_mul_right _ (show 0 < z^d*z^(j-1) by positivity)
  refine ((failure_estimate n d j hz.le hz.le hzu).trans hb).trans ?_
  calc
    _ ≤ Real.exp (18*j) * (((12*n).choose d : ℝ) * x^d) :=
      le_mul_of_one_le_right (by positivity) hc
    _ ≤ Real.exp (18*j) * (((12*n).choose d : ℝ) * (x^(2*j) * (z^d * z^(j-1)))) := by
      gcongr
    _ = _ := by unfold x; ring

theorem small_mass (n j : ℕ) (hj : 0 < j) (hn : j ≤ n) :
    ((2*n).choose j : ℝ) * (Real.exp (18*j) * ((j : ℝ)/n)^(2*j)) ≤
      (Real.exp 20 * ((j : ℝ)/n))^j := by
  have hn' : 0 < n := by omega
  let x : ℝ := (j : ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have heq : x * n = j := div_mul_cancel₀ _ (by positivity)
  have h : ((2*n).choose j : ℝ) * x^j ≤ Real.exp (2*j) := by
    calc
      _ = x^j * (1 : ℝ)^(2*n-j) * (2*n).choose j := by ring
      _ ≤ (x+1)^(2*n) := by
        rw [add_pow]
        exact single_le_sum (f := fun i => x^i * (1 : ℝ)^(2*n-i) * (2*n).choose i)
          (fun i _ => by positivity) (mem_range.mpr (by omega))
      _ ≤ (Real.exp x)^(2*n) := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; nlinarith
  calc
    _ = (((2*n).choose j : ℝ) * x^j) * (Real.exp (18*j) * x^j) := by unfold x; ring
    _ ≤ Real.exp (2*j) * (Real.exp (18*j) * x^j) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
      unfold x
      ring_nf

end EMG.TightCharge.Pairing
