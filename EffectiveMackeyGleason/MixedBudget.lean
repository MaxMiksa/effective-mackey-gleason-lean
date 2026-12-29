import EffectiveMackeyGleason.MixedThreshold
import EffectiveMackeyGleason.MixedEntropy

noncomputable section
namespace EMG.TightCharge.Pairing
open Finset

/-- Translate the uniform entropy surplus into a budget for one cut size. -/
theorem cut_budget {m x y : ℝ} (hm : 0 < m)
    (h : 1/4 < Real.exp 20 * x) (s : x/1000 ≤ excess x y)
    {f b c : ℝ} (hf : f ≤ Real.exp (m * cost x y))
    (hb : b ≤ Real.exp (m * H 2 x)) (hp : 0 < b)
    (hc : Real.exp (m * H 12 y) ≤ (12*m+1)*c) :
    f ≤ c * ((12*m+1)*Real.exp (-(m/(8000*Real.exp 20))) / b) := by
  have he := Real.exp_pos 20
  have a : 1/(8000*Real.exp 20) ≤ x/2000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h]
  have e : m * cost x y + m * H 2 x ≤ m * H 12 y + -(m/(8000*Real.exp 20)) := by
    unfold excess at s
    have q : cost x y + H 2 x ≤ H 12 y - 1/(8000*Real.exp 20) := by
      linarith only [a,s]
    rw [← mul_add,← mul_one_div m,← mul_neg,← mul_add]
    exact mul_le_mul_of_nonneg_left q hm.le
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hp).mpr
  calc
    f*b ≤ Real.exp (m * cost x y) * Real.exp (m * H 2 x) :=
      mul_le_mul hf hb hp.le (Real.exp_pos _).le
    _ ≤ Real.exp (m * H 12 y) * Real.exp (-(m/(8000*Real.exp 20))) := by
      rw [← Real.exp_add,← Real.exp_add]
      exact Real.exp_le_exp.mpr e
    _ ≤ (12*m+1)*c*Real.exp (-(m/(8000*Real.exp 20))) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = _ := by ring

theorem uniform_budget (n : ℕ)
    (ht : ((n:ℝ)+1)*(12*n+1)*Real.exp (-((n:ℝ)/(8000*Real.exp 20))) ≤ 1/2)
    (bounds : ∀ j d : ℕ, 0 < j → j ≤ n → 5*j ≤ d → d ≤ 7*j →
      1/4 < Real.exp 20 * ((j : ℝ)/n) →
      (#(failures n d j) : ℝ) * ((2*n).choose j : ℝ) ≤
        ((12*n).choose d : ℝ) * ((12*(n:ℝ)+1)*Real.exp (-((n:ℝ)/(8000*Real.exp 20))))) :
    Nonempty (Mixed n) := by
  let t := (12*(n:ℝ)+1)*Real.exp (-((n:ℝ)/(8000*Real.exp 20)))
  let u (j : ℕ) := t / ((2*n).choose j : ℝ)
  have pos (j : ℕ) (h : j ≤ n) : 0 < ((2*n).choose j : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : j ≤ 2*n)
  apply large_cuts_suffice n u (by intro j; unfold u t; positivity)
  · calc
      _ = ∑ _j ∈ range (n+1), t := by
        refine sum_congr rfl fun j hj => ?_
        exact mul_div_cancel₀ t (pos j (Nat.le_of_lt_succ (mem_range.mp hj))).ne'
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        unfold t
        rwa [← mul_assoc]
  · intro j d hj hjn hd he h
    unfold u
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (pos j hjn)).mpr (bounds j d hj hjn hd he h)

end EMG.TightCharge.Pairing
