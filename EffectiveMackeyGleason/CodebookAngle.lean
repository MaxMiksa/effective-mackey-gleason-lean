import EffectiveMackeyGleason.CodebookRank
import EffectiveMackeyGleason.CodebookMatching
import EffectiveMackeyGleason.CodebookMatrix

noncomputable section
namespace EMG.Codebook
open Matrix Equiv Finset
open EffectiveMackeyGleason.Matching (Mat centered tr weight)
open EMG.Compression (matrixMean)
open EMG.Reflected (trace_law count upper strict)
open EffectiveMackeyGleason.Mirror (moment Tails)
variable {n : ℕ}

def correlation (p : Mat n) (σ : Perm (Fin n)) (s : Signs n) :=
  matrixMean (centered p * oriented σ s * centered p * oriented σ s)

theorem unorient (p : Mat n) (σ : Perm (Fin n)) (s : Signs n) :
    correlation p σ s =
      tr n (centered p * reflection σ s * centered p * reflection σ s) / n := by
  unfold correlation oriented
  split <;> simp [matrixMean,tr]

/-- The signed reflection distribution works simultaneously for all projections. -/
theorem correlation_bound (hn : 124 ≤ n) {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) :
    avg (fun σ : Perm (Fin n) => avg (correlation p σ)) ≤
      matrixMean p * (1 - matrixMean p) / 41 := by
  let r := matrixMean p
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have trp : p.trace.re = r * n := by simp [r,matrixMean,pos.ne']
  have h : (centered p).IsHermitian := hp.sub (by simp [Matrix.IsHermitian])
  have z : (centered p).trace.re = 0 := by
    change (p - r • (1 : Mat n)).trace.re = 0
    simp [trace_smul,trp]
  have t := reflection_trace hn (centered p) h z
  have a : (centered p * centered p).trace.re = r*(1-r)*n := by
    change ((p-r • (1 : Mat n))*(p-r • (1 : Mat n))).trace.re = _
    simp [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,e,trace_smul,trp]
    ring
  rw [a] at t
  change _ ≤ r*(1-r)/41
  simp only [avg,unorient,← mul_div_assoc,← Finset.sum_div]
  apply (div_le_iff₀ pos).mpr
  exact t.trans_eq (by ring)

theorem reflection_distance [NeZero n] {p : Mat n} (e : p*p=p)
    (σ : Perm (Fin n)) (s : Signs n) :
    4 * distance p (negative σ s) = matrixMean p * (1-matrixMean p) - correlation p σ s := by
  apply distance_identity e (negative_sq σ s) (oriented_sq σ s)
  rw [negative,← add_smul,add_halves,one_smul,sub_sub_cancel]

theorem avg_mul {α : Type} [Fintype α] (r : ℝ) (f : α → ℝ) :
    avg (fun i => r * f i) = r * avg f := by
  simp only [avg,mul_left_comm (weight α) r, mul_sum]

theorem matched_gain (hn : 124 ≤ n) {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) :
    20/41 * (matrixMean p * (1-matrixMean p)) ≤
      2 * avg (fun σ : Perm (Fin n) => avg (fun s : Signs n => distance p (negative σ s))) := by
  letI : NeZero n := ⟨by omega⟩
  have t := congrArg (fun f : Perm (Fin n) → Signs n → ℝ => avg fun σ => avg (f σ))
    (funext fun σ => funext (reflection_distance e σ))
  dsimp only at t
  simp only [avg_mul,avg_sub,avg_const] at t
  linarith [correlation_bound hn hp e]

end EMG.Codebook
