import EffectiveMackeyGleason.RealizeMesh
import EffectiveMackeyGleason.FineMatrix
import EffectiveMackeyGleason.TrialCenter

noncomputable section
namespace EMG.Realize
open Finset Compression OddFit Cascade
open EffectiveMackeyGleason Matching FineMatrix
open scoped Matrix.L2OpNorm

variable {n m : ℕ}

def symmetryUnit (a : Trial n) : unitary (Space n) := by
  let s := symmetry a.1 a.2
  have h : star s = s := symmetry_star a.1 a.2
  exact ⟨s,by rw [h]; exact symmetry_sq _ _,by rw [h]; exact symmetry_sq _ _⟩

def opposite (a : Trial n) (p : Point n) := reflect (symmetryUnit a) p

theorem opposite_val (a : Trial n) (p : Point n) :
    (opposite a p).val = symmetry a.1 a.2 * p.val * symmetry a.1 a.2 := by
  let s := symmetry a.1 a.2
  change s * p.val * star s = _
  rw [show star s = s from symmetry_star _ _]

theorem pinch_pair (a : Trial n) (p : Point n) :
    pinch p.val a + pinch p.val a = p.val + (opposite a p).val := by
  rw [opposite_val,pinch_add]

theorem pinch_map (a : Trial n) (p : Point n) :
    compress (symmetryUnit a) p.val = pinch p.val a := by
  change (1/2:ℝ) • (p.val + (opposite a p).val) = _
  rw [opposite_val]
  rfl

def child (a : Trial n) (p : Point n) (k : Fin m) :=
  level (pinch_star p.property.1 a) k

theorem child_mesh (hm : 0 < m) (a : Trial n) (p : Point n) :
    ‖mean (fun k : Fin m => (child a p k).val) - compress (symmetryUnit a) p.val‖ ≤
      1/(m:ℝ) := by
  rw [pinch_map]
  exact pair_mesh hm p (opposite a p) (pinch_star p.property.1 a) (pinch_pair a p)

theorem child_grid (m : ℕ) (a : Trial n) (p : Point n) (g : ℝ → ℝ) :
    mean (fun k : Fin m => g (matrixMean (child a p k).val)) =
      TerminalMix.grid m g (closedTail p.property.1 a) := by
  simp only [mean,smul_eq_mul,inv_mul_eq_div,child,level_trace,TerminalMix.grid,closedTail]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => g (Reflected.count Reflected.upper
    (pinch_star p.property.1 a).eigenvalues (((i:ℝ)+1)/m)))]

theorem trial_law (b : Route) (hn : divisor b + 1 ≤ n) (j m : ℕ) (p : Point n) :
    Law b j m (FineMatrix.mass (n:=n)) (matrixMean p.val)
      (fun a => mean (fun k : Fin m => shape b (j+1) (matrixMean (child a p k).val))) := by
  letI : NeZero n := ⟨by omega⟩
  refine Or.inr ⟨FineMatrix.quadratic p.val,closedTail p.property.1,openTail p.property.1,
    fun a => (law p.property.1 p.property.2 a).1,
    fun a => (law p.property.1 p.property.2 a).2,?_,fun a => child_grid m a p _⟩
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hk : 0 < divisor b := by cases b <;> decide
  rw [Fintype.sum_prod_type]
  simpa only [FineMatrix.mass,FineMatrix.quadratic,← mul_sum,mul_assoc] using
    projection_average_degree hk hn p.val p.property.1 p.property.2

theorem trial_expectation (b : Route) (hn : divisor b + 1 ≤ n)
    {j : ℕ} (hj : j < Cascade.depth b) (hm : 0 < m) (p : Point n) :
    ∑ a : Trial n, FineMatrix.mass a *
      mean (fun k : Fin m => shape b (j+1) (matrixMean (child a p k).val)) ≤
      rate b j * shape b j (matrixMean p.val) + 2/(m:ℝ) := by
  letI : NeZero n := ⟨by omega⟩
  exact Cascade.average b hj (matrixMean_range p.property.1 p.property.2) hm
    (fun a => (mass_pos a).le) (mass_sum n) (trial_law b hn j m p)

end EMG.Realize
