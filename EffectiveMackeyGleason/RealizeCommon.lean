import EffectiveMackeyGleason.RealizeLaw

noncomputable section
namespace EMG.Realize
open Finset Compression OddFit
open Cascade (Route divisor shape rate)
open EffectiveMackeyGleason.FineMatrix
open scoped Matrix.L2OpNorm

variable {n m j : ℕ} {ι : Type*} [Fintype ι]

/-- A single cut works for the whole weighted table. Both the trace
estimate and the operator approximation use the same spectral projections. -/
theorem common_cut_mesh (b : Route) (hn : divisor b + 1 ≤ n)
    (hj : j < Cascade.depth b) (hm : 0 < m)
    (p : ι → Point n) (c : ι → ℝ) (hc : ∑ i, |c i| ≤ 1) :
    ∃ (e : Point n) (v : ι → Fin m → Point n) (D : Space n →L[ℝ] Space n),
      ‖D‖ ≤ 1 ∧ (∀ i, D (p i).val = diagonal e.val (p i).val) ∧
      (∀ i, ‖mean (fun k => (v i k).val) - D (p i).val‖ ≤ 1/(m:ℝ)) ∧
      (∀ i k, matrixMean (v i k).val = profile e.property.1 (p i).property.1
        (((k.val:ℝ)+1)/m)) ∧
      ∑ i, |c i| * mean (fun k => shape b (j+1) (matrixMean (v i k).val)) ≤
        rate b j * (∑ i, |c i| * shape b j (matrixMean (p i).val)) + 2/(m:ℝ) := by
  obtain ⟨a,h⟩ := select_trial c _
    (fun i a => mean (fun k : Fin m => shape b (j+1) (matrixMean (child a (p i) k).val)))
    (fun i => trial_expectation b hn hj hm (p i))
  refine ⟨⟨cut a,cut_star a,cut_idempotent a⟩,fun i k => child a (p i) k,
    compress (symmetryUnit a),compress_norm _,?_,fun i => child_mesh hm a (p i),?_,h.trans ?_⟩
  · intro i
    exact (pinch_map a (p i)).trans (diagonal_cut a _).symm
  · intro i k
    change matrixMean (child a (p i) k).val =
      profile (cut_star a) (p i).property.1 _
    rw [profile_cut]
    exact level_trace (pinch_star (p i).property.1 a) k
  simp only [mul_add,sum_add_distrib,← sum_mul]
  apply add_le_add
  · rw [mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
      (by positivity : (0:ℝ) ≤ 2/(m:ℝ))

end EMG.Realize
