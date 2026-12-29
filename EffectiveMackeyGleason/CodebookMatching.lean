import EffectiveMackeyGleason.CodebookPairs
import EffectiveMackeyGleason.CodebookEnergy

noncomputable section
namespace EMG.Codebook
open Finset Equiv Matrix
open EffectiveMackeyGleason.Matching (Mat cell cell_mul cell_trace tr sign sign_average weight)
variable {n : ℕ}

def entry (y : Mat n) (σ : Perm (Fin n)) (i j : Fin n) :=
  tr n (y * block σ i * y * block σ j)

theorem signs (y : Mat n) (σ : Perm (Fin n)) :
    avg (fun s : Signs n => tr n (y * reflection σ s * y * reflection σ s)) =
      ∑ i, ∑ j, if label i = label j then entry y σ i j else 0 := by
  have exp (s : Signs n) :
      tr n (y * reflection σ s * y * reflection σ s) =
        ∑ i, ∑ j, sign s (label i) * sign s (label j) * entry y σ i j := by
    unfold reflection
    simp only [mul_sum,sum_mul,map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    cases a : s (label i) <;> cases b : s (label j) <;> simp [entry,sign,a,b]
  simp_rw [exp, avg_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold avg
  simp only [← mul_assoc (weight (Signs n)) _ (entry y σ i j),← sum_mul]
  rw [sign_average]
  simp

theorem entry_self (y : Mat n) (σ : Perm (Fin n)) (i : Fin n) :
    entry y σ i i ≤ energy y (σ i) (σ (partner i)) := by
  change (y * cell _ _ * y * cell _ _).trace.re ≤ _
  rw [cell_trace]
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,energy,pow_two])

theorem entry_pair (hn : 124 ≤ n) (y : Mat n) (hy : y.IsHermitian)
    (hz : y.trace.re = 0) (i : Fin n) (hi : i ≠ partner i) :
    avg (fun σ : Perm (Fin n) => entry y σ i (partner i)) ≤ 0 := by
  let a := fun i => (y i i).re
  have ha : ∑ i, a i = 0 := by simpa [a,Matrix.trace,Complex.re_sum] using hz
  have zero (j : Fin n) : (y j j).im = 0 := by
    have k := congrArg Complex.im (hy.apply j j)
    rw [Complex.star_def,Complex.conj_im] at k
    linarith
  have e (σ : Perm (Fin n)) : entry y σ i (partner i) = a (σ i) * a (σ (partner i)) := by
    change (y * cell _ _ * y * cell _ _).trace.re = _
    simp [cell_trace,twice,Complex.mul_re,zero,a,mul_comm]
  simp_rw [e]
  have b : (124:ℝ) ≤ n := by exact_mod_cast hn
  apply nonpos_of_mul_nonpos_right _ (show 0 < (n:ℝ)*(n-1:ℝ) from
    mul_pos (by linarith) (by linarith))
  exact (uniform_two (fun i j => a i * a j) hi).trans_le (off_centered a ha)

def cost (y : Mat n) (i j : Fin n) :=
  (if i = j then (if partner i = i then diagTotal y / n else 0) +
    off (energy y) / (n * ((n:ℝ)-1)) else 0) +
  (if partner i = i then if partner j = j then
    off (energy y) / (n * ((n:ℝ)-1)) else 0 else 0)

theorem entry_bound (hn : 124 ≤ n) (y : Mat n) (hy : y.IsHermitian)
    (hz : y.trace.re = 0) (i j : Fin n) :
    avg (fun σ : Perm (Fin n) => if label i = label j then entry y σ i j else 0) ≤
      cost y i j := by
  have b : (124:ℝ) ≤ n := by exact_mod_cast hn
  have u : 0 ≤ off (energy y) / (n * ((n:ℝ)-1)) :=
    div_nonneg (energy_nonneg y) (mul_nonneg (by linarith) (by linarith))
  have v : 0 ≤ diagTotal y / n := div_nonneg (diag_nonneg y) (by positivity)
  have w : 0 ≤ cost y i j := by unfold cost; split_ifs <;> linarith
  by_cases h : label i = label j
  · simp only [if_pos h]
    by_cases ne : i = j
    · subst j
      apply (avg_le (fun σ => entry_self y σ i)).trans
      by_cases e : partner i = i
      · have t : avg (fun σ : Perm (Fin n) => energy y (σ i) (σ i)) = diagTotal y / n := by
          rw [eq_div_iff (by linarith : (n:ℝ) ≠ 0),mul_comm]
          exact uniform_one (fun k => energy y k k) i
        simp only [cost,e,t,if_true]
        linarith
      · rw [mean_energy hn y (Ne.symm e)]
        simp [cost,e]
    rcases label_cases h with eq | eq | ⟨a,d⟩
    · exact (ne eq).elim
    · subst j
      exact (entry_pair hn y hy hz i ne).trans w
    · have f (σ : Perm (Fin n)) : entry y σ i j ≤ energy y (σ i) (σ j) := by
        change (y * cell _ _ * y * cell _ _).trace.re ≤ _
        rw [cell_trace,a,d]
        apply (Complex.re_le_norm _).trans_eq
        rw [norm_mul,energy,pow_two,← hy.apply (σ i) (σ j),norm_star]
      apply (avg_le f).trans
      rw [mean_energy hn y ne]
      simp [cost,ne,a,d]
  · simp only [if_neg h,avg_const]; exact w

theorem total_cost (hn : 124 ≤ n) (y : Mat n) :
    ∑ i, ∑ j, cost y i j ≤ (diagTotal y + off (energy y))/41 := by
  have t (r : ℝ) : (∑ i : Fin n, if partner i = i then r else 0) = (fixed n:ℝ) * r := by
    rw [← sum_filter,sum_const,fixed_count hn,nsmul_eq_mul]
  apply le_trans _ (scalar_bound hn (diag_nonneg y) (energy_nonneg y))
  simp only [cost,sum_add_distrib,sum_ite_eq,mem_univ,if_true,← ite_sum_zero,t,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem reflection_trace (hn : 124 ≤ n) (y : Mat n) (hy : y.IsHermitian)
    (hz : y.trace.re = 0) :
    avg (fun σ : Perm (Fin n) => avg (fun s : Signs n =>
      tr n (y * reflection σ s * y * reflection σ s))) ≤ (y*y).trace.re / 41 := by
  have h : (y*y).trace.re = diagTotal y + off (energy y) := by
    simp [Matrix.trace,Complex.re_sum,EMG.Compression.hermitian_square_diag hy,
      diagTotal,off,energy]
  rw [h]
  simp_rw [signs,avg_sum]
  exact le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => entry_bound hn y hy hz i j)
    (total_cost hn y)

end EMG.Codebook
