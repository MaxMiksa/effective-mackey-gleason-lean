import EffectiveMackeyGleason.CodebookBounds
import EffectiveMackeyGleason.FineMatrix

noncomputable section
namespace EMG.Codebook
open Finset Equiv Matrix
open EffectiveMackeyGleason.Matching (Mat centered symmetry symmetry_sq projection_average_degree)
open EffectiveMackeyGleason.FineMatrix
open EffectiveMackeyGleason.Mirror (moment trace_defect centered_trace)
open EMG.Compression (matrixMean)
open EMG.Reflected (traceMean cyclic)

variable {n : ℕ}

def distance (p e : Mat n) := matrixMean (e*p*(1-e)*p*e)

theorem distance_identity [NeZero n] {p e s : Mat n}
    (hp : p*p=p) (he : e*e=e) (hs : s*s=1) (h : s = 1-(e+e)) :
    4 * distance p e = matrixMean p * (1-matrixMean p) -
      matrixMean (centered p * s * centered p * s) := by
  let z := matrixMean p • (1 : Mat n)
  have t : traceMean ((p-z)*s*(p-z)*s) = traceMean (p*s*p*s) - matrixMean p ^ 2 := by
    apply centered_trace traceMean cyclic hs
    · simp [z,mul_smul_comm,smul_mul_assoc]
    · change matrixMean _ = _
      simp [z,matrixMean,mul_smul_comm,trace_smul,pow_two,div_eq_mul_inv,mul_assoc]
      left
      have pos : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
      field_simp
      ring
    · change matrixMean _ = _
      have hn : (Fintype.card (Fin n):ℝ) ≠ 0 := by positivity
      simp [z,matrixMean,mul_smul_comm,smul_mul_assoc,trace_smul,pow_two,hn]
      ring
  have u : traceMean (p*s*p*s) = traceMean p - 4 * distance p e := by
    rw [h]
    exact trace_defect traceMean cyclic hp he
  rw [u] at t
  change matrixMean (centered p*s*centered p*s) = matrixMean p - _ - _ at t
  rw [t]
  ring

theorem trial_distance [NeZero n] {p : Mat n} (hp : p*p=p) (a : Trial n) :
    4 * distance p (cut a) = matrixMean p * (1-matrixMean p) - quadratic p a := by
  apply distance_identity hp (cut_idempotent a) (symmetry_sq a.1 a.2)
  rw [cut,← add_smul,add_halves,one_smul,sub_sub_cancel]

theorem trial_moment [NeZero n] {p : Mat n} (hp : p.IsHermitian) (e : p*p=p)
    (a : Trial n) : moment (matrixMean p) (closedTail hp a) = 2 * distance p (cut a) := by
  rw [(law hp e a).2, ← trial_distance e]
  ring

theorem average_distance (hn : 124 ≤ n) {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) :
    20/41 * (matrixMean p * (1-matrixMean p)) ≤
      2 * ∑ a : Trial n, mass a * distance p (cut a) := by
  letI : NeZero n := ⟨by omega⟩
  have h : ∑ a : Trial n, mass a * quadratic p a ≤ matrixMean p * (1-matrixMean p)/41 := by
    rw [Fintype.sum_prod_type]
    simpa only [mass,quadratic,← mul_sum,mul_assoc,Nat.cast_ofNat] using
      projection_average_degree (k:=41) (by decide) (by omega) p hp e
  have t := congrArg (fun f : Trial n → ℝ => ∑ a, mass a * f a)
    (funext (trial_distance e))
  dsimp only at t
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mass_sum, one_mul,
    mul_left_comm (mass _) (4:ℝ), ← mul_sum] at t
  linarith

theorem average_moment (hn : 124 ≤ n) {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) :
    20/41 * (matrixMean p * (1-matrixMean p)) ≤
      ∑ a : Trial n, mass a * moment (matrixMean p) (closedTail hp a) := by
  letI : NeZero n := ⟨by omega⟩
  simp_rw [trial_moment hp e, mul_left_comm (mass _) (2:ℝ), ← mul_sum]
  exact average_distance hn hp e

end EMG.Codebook
