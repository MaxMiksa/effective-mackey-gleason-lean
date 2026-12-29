import EffectiveMackeyGleason.CodebookAngle
import EffectiveMackeyGleason.CodebookCuts

noncomputable section
namespace EMG.Codebook
open Matrix Equiv Finset
open EffectiveMackeyGleason.Matching (Mat)
open EMG.Compression (matrixMean)
open EMG.Reflected (trace_law count upper strict)
open EffectiveMackeyGleason.Mirror (moment Tails)
variable {n : ℕ}

def pinched (p : Mat n) (σ : Perm (Fin n)) (s : Signs n) :=
  (1/2 : ℝ) • (p + oriented σ s * p * oriented σ s)

theorem pinched_star {p : Mat n} (hp : p.IsHermitian) (σ : Perm (Fin n)) (s : Signs n) :
    (pinched p σ s).IsHermitian := by
  simp [IsHermitian,pinched,hp.eq,(oriented_star σ s).eq,Matrix.mul_assoc]

theorem pinched_cut (p : Mat n) (σ : Perm (Fin n)) (s : Signs n) :
    let e := negative σ s
    e*p*e + (1-e)*p*(1-e) = pinched p σ s := by
  have h : oriented σ s = 1 - (negative σ s + negative σ s) := by
    rw [negative,← add_smul,add_halves,one_smul,sub_sub_cancel]
  dsimp only [pinched]
  rw [h]
  generalize negative σ s = a
  have b : a*p*a + (1-a)*p*(1-a) + (a*p*a + (1-a)*p*(1-a)) =
      p + (1-(a+a))*p*(1-(a+a)) := by noncomm_ring
  rw [← b,smul_add,← add_smul,add_halves,one_smul]

def profile {p : Mat n} (hp : p.IsHermitian) (σ : Perm (Fin n)) (s : Signs n) :=
  count upper (pinched_star hp σ s).eigenvalues

theorem spectral_law [NeZero n] {p : Mat n} (hp : p.IsHermitian) (e : p*p=p)
    (σ : Perm (Fin n)) (s : Signs n) :
    Tails (matrixMean p) (profile hp σ s) (count strict (pinched_star hp σ s).eigenvalues) ∧
      moment (matrixMean p) (profile hp σ s) = 2 * distance p (negative σ s) := by
  have u : pinched p σ s + pinched p σ s = p + oriented σ s * p * oriented σ s := by
    rw [pinched,← add_smul,add_halves,one_smul]
  obtain ⟨a,b⟩ := trace_law e hp (oriented_sq σ s) (oriented_star σ s) u (pinched_star hp σ s)
  refine ⟨a,?_⟩
  change moment (matrixMean p) (profile hp σ s) =
    (matrixMean p * (1-matrixMean p) - correlation p σ s)/2 at b
  rw [b,← reflection_distance e]
  ring

theorem spectral_gain (hn : 124 ≤ n) {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) :
    20/41 * (matrixMean p * (1-matrixMean p)) ≤
      avg (fun σ : Perm (Fin n) => avg (fun s : Signs n =>
        moment (matrixMean p) (profile hp σ s))) := by
  letI : NeZero n := ⟨by omega⟩
  simp_rw [fun σ s => (spectral_law hp e σ s).2,avg_mul]
  exact matched_gain hn hp e

end EMG.Codebook
