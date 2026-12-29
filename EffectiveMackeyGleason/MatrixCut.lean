import EffectiveMackeyGleason.FiniteCut
import EffectiveMackeyGleason.MatrixTrace

noncomputable section
namespace EMG.MatrixCut
open Flat Balanced Matrix Finset Compression
variable {I J : Type*} [Fintype I] [DecidableEq I] {s : Finset J} {a w : J → ℝ}

omit [DecidableEq I] in
theorem weight [Nonempty I] {c : I → Bool} (n : 2 ≤ Fintype.card I)
    (hc : size c = Fintype.card I / 2) (b : Bool) :
    1/3 ≤ cutWeight c b ∧ cutWeight c b ≤ 2/3 := by
  have hn : 0 < (Fintype.card I:ℝ) := by positivity
  have h : Fintype.card (CutSide c true) = size c := Fintype.card_subtype _
  obtain ⟨l,r⟩ := half_bounds n hc
  have eq := cutSide_card c
  rw [h] at eq
  cases b <;> unfold cutWeight <;> rw [le_div_iff₀ hn,div_le_iff₀ hn] <;>
    constructor <;> linarith [show (Fintype.card (CutSide c true) : ℝ) = size c by exact_mod_cast h]

omit [DecidableEq I] in
theorem identify (p : Mat I) (c : I → Bool) :
    FiniteCut.mass p c / Fintype.card I = cutEnergy p c := by
  unfold FiniteCut.mass cross cutEnergy
  simp [mark,ite_mul]

omit [DecidableEq I] in
theorem trace_mean [Nonempty I] {p : Mat I} (hp : p.IsHermitian) :
    trace p = (Fintype.card I:ℂ) * matrixMean p := by
  have e : star (trace p) = trace p := by rw [← trace_conjTranspose,hp.eq]
  have im := congrArg Complex.im e
  simp only [Complex.star_def,Complex.conj_im] at im
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp [matrixMean, mul_div_cancel₀ _ hn]
  · simp; linarith

theorem rotate_projection {U p : Mat I} (hu : U * Uᴴ = 1) (hp : p.IsHermitian)
    (hi : p * p = p) :
    (rotate U p).IsHermitian ∧ rotate U p * rotate U p = rotate U p ∧
      matrixMean (rotate U p) = matrixMean p := by
  have e := Matrix.mul_eq_one_comm.mp hu
  constructor
  · show (U * p * Uᴴ)ᴴ = U * p * Uᴴ
    rw [conjTranspose_mul,conjTranspose_mul,hp.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  constructor
  · simp only [rotate,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,e,Matrix.one_mul,← Matrix.mul_assoc p p,hi]
  · rw [matrixMean,rotate,trace_mul_cycle,e,Matrix.one_mul,matrixMean]

theorem common [Nonempty I] (p : J → Mat I) (n : 2 ≤ Fintype.card I)
    (ha : ∀ k ∈ s, 0 ≤ a k)
    (sa : ∀ k ∈ s, (p k).IsHermitian) (pr : ∀ k ∈ s, p k*p k = p k) :
    ∃ (U : Mat I) (c : I → Bool), U * Uᴴ = 1 ∧ size c = Fintype.card I / 2 ∧
      (∀ b, 1/3 ≤ cutWeight c b ∧ cutWeight c b ≤ 2/3) ∧
      (∑ k ∈ s, a k * (matrixMean (p k)*(1-matrixMean (p k)))) ≤
        12 * ∑ k ∈ s, a k * cutEnergy (rotate U (p k)) c := by
  obtain ⟨U,c,hu,hc,h⟩ := FiniteCut.select (r:=fun k => matrixMean (p k)) p ha n
    (fun k hk => trace_mean (sa k hk)) (fun k hk => (sa k hk).eq) pr
  refine ⟨U,c,hu,hc,weight n hc,?_⟩
  simpa only [identify] using h

end EMG.MatrixCut
