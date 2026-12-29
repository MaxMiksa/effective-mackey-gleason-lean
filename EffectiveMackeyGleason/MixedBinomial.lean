import EffectiveMackeyGleason.MixedEntropy

noncomputable section
namespace EMG.TightCharge.Pairing

/-- The weighted binomial terms attain their maximum at the index
determined by the odds ratio. -/
theorem binomial_mode_bound (N b : ℕ) (t : ℝ) (ht : 0 < t)
    (balance : ((N : ℝ) - b) * t = b) (k : ℕ) (hk : k ≤ N) :
    t^k * (N.choose k : ℝ) ≤ t^b * (N.choose b : ℝ) := by
  let w := fun i : ℕ => t^i * (N.choose i : ℝ)
  have nonneg (i) : 0 ≤ w i := by unfold w; positivity
  have step (i : ℕ) (hi : i ≤ N) :
      w (i+1) * ((i:ℝ)+1) = w i * (((N:ℝ)-i)*t) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N i)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_add,Nat.cast_one] at h
    unfold w
    rw [pow_succ,mul_assoc _ (N.choose (i+1) : ℝ),h]
    ring
  have low (i : ℕ) (hi : i < b) (hN : i ≤ N) : w i ≤ w (i+1) := by
    have hib : (i:ℝ)+1 ≤ b := by exact_mod_cast hi
    have c : (i:ℝ)+1 ≤ ((N:ℝ)-i)*t := by
      apply hib.trans
      rw [← balance]
      exact mul_le_mul_of_nonneg_right (by linarith) ht.le
    apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)+1 by positivity)
    rw [step i hN]
    exact mul_le_mul_of_nonneg_left c (nonneg i)
  have high (i : ℕ) (hi : b ≤ i) (hN : i ≤ N) : w (i+1) ≤ w i := by
    have hbi : (b:ℝ) ≤ i := by exact_mod_cast hi
    have c : ((N:ℝ)-i)*t ≤ (i:ℝ)+1 := by
      calc
        _ ≤ ((N:ℝ)-b)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
        _ = b := balance
        _ ≤ _ := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)+1 by positivity)
    rw [step i hN]
    exact mul_le_mul_of_nonneg_left c (nonneg i)
  have hb : b ≤ N := by
    by_contra! h
    have h' : (N:ℝ) < b := by exact_mod_cast h
    have z := mul_neg_of_neg_of_pos (sub_neg.mpr h') ht
    linarith [Nat.cast_nonneg (α := ℝ) b]
  rcases le_total k b with h|h
  · have up (i : ℕ) (hki : k ≤ i) (hib : i ≤ b) : w k ≤ w i := by
      induction i, hki using Nat.le_induction with
      | base => exact le_rfl
      | succ i _ ih => exact (ih (by omega)).trans (low i hib (by omega))
    exact up b h le_rfl
  · have down (i : ℕ) (hbi : b ≤ i) (hi : i ≤ N) : w i ≤ w b := by
      induction i, hbi using Nat.le_induction with
      | base => exact le_rfl
      | succ i h' ih => exact (high i h' (by omega)).trans (ih (by omega))
    exact down k h hk

theorem binomial_sum_bounds (N b : ℕ) (t : ℝ) (ht : 0 < t) (hb : b ≤ N)
    (balance : ((N : ℝ) - b) * t = b) :
    (N.choose b : ℝ) ≤ (t+1)^N/t^b ∧
      (t+1)^N/t^b ≤ ((N:ℝ)+1)*(N.choose b : ℝ) := by
  let w := fun k : ℕ => t^k * (N.choose k : ℝ)
  have total : (t+1)^N = ∑ k ∈ Finset.range (N+1), w k := by
    simp only [add_pow,one_pow,mul_one,w]
  have lower : w b ≤ (t+1)^N := by
    rw [total]
    exact Finset.single_le_sum (f := w) (fun i _ => by unfold w; positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
  have upper : (t+1)^N ≤ ((N:ℝ)+1)*w b := by
    rw [total]
    calc
      _ ≤ ∑ _k ∈ Finset.range (N+1), w b := by
        apply Finset.sum_le_sum
        intro k hk
        exact binomial_mode_bound N b t ht balance k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ = _ := by simp [nsmul_eq_mul]
  rw [le_div_iff₀ (pow_pos ht b),div_le_iff₀ (pow_pos ht b)]
  unfold w at lower upper
  constructor <;> linarith

/-- The entropy exponential equals the binomial sum divided by the
weight of its modal term. -/
theorem choose_entropy (n a b : ℕ) (hn : 0 < n) (hb : 0 < b) (ha : b < a*n) :
    let e := Real.exp ((n:ℝ)*H (a:ℝ) ((b:ℝ)/n))
    ((a*n).choose b:ℝ) ≤ e ∧ e ≤ ((a:ℝ)*n+1)*((a*n).choose b:ℝ) := by
  let q := (b:ℝ)/n
  let t := q/((a:ℝ)-q)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have ha' : (b:ℝ) < (a:ℝ)*n := by exact_mod_cast ha
  have hq : 0 < q := div_pos hb' hn'
  have hqa : q < (a:ℝ) := (div_lt_iff₀ hn').mpr ha'
  have hd := sub_pos.mpr hqa
  have ht : 0 < t := div_pos hq hd
  have eq : (n:ℝ)*q = b := mul_div_cancel₀ _ hn'.ne'
  have bal : (((a*n:ℕ):ℝ)-b)*t = b := by
    rw [Nat.cast_mul,show (a:ℝ)*n-b = n*((a:ℝ)-q) by linarith]
    unfold t
    rw [mul_assoc,mul_div_cancel₀ _ hd.ne',eq]
  have form : t+1 = (a:ℝ)/((a:ℝ)-q) := by
    unfold t
    field_simp
  have e : Real.exp ((n:ℝ)*H (a:ℝ) q) = (t+1)^(a*n)/t^b := by
    apply Real.log_injOn_pos (Real.exp_pos _) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_exp,Real.log_div (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,form,Real.log_div (hq.trans hqa).ne' hd.ne']
    unfold H L t
    rw [Real.log_div hq.ne' hd.ne',Nat.cast_mul]
    linear_combination (Real.log ((a:ℝ)-q) - Real.log q) * eq
  change ((a*n).choose b:ℝ) ≤ Real.exp ((n:ℝ)*H (a:ℝ) q) ∧
    Real.exp ((n:ℝ)*H (a:ℝ) q) ≤ ((a:ℝ)*n+1)*((a*n).choose b:ℝ)
  rw [e,← Nat.cast_mul]
  exact binomial_sum_bounds (a*n) b t ht ha.le bal

end EMG.TightCharge.Pairing
