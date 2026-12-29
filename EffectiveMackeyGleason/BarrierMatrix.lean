import EffectiveMackeyGleason.Barrier

open MeasureTheory Set Finset Matrix
open scoped Matrix ComplexOrder
noncomputable section
namespace EffectiveMackeyGleason.Barrier
open EMG.Compression

variable {I : Type*} [Fintype I] [DecidableEq I] {P S D : Matrix I I ℂ}

def pinching (P S : Matrix I I ℂ) := (1/2:ℝ) • (P + S*P*S)

omit [DecidableEq I] in
theorem pinching_psd (hp : P.PosSemidef) (hs : S.IsHermitian) :
    (pinching P S).PosSemidef := by
  have ht := hp.conjTranspose_mul_mul_same S
  rw [hs.eq] at ht
  have ha := hp.add ht
  constructor
  · unfold Matrix.IsHermitian pinching
    rw [conjTranspose_smul,star_trivial,ha.1.eq]
  intro x
  unfold pinching
  rw [smul_mulVec_assoc,dotProduct_smul]
  have hx := ha.2 x
  exact ⟨by rw [Complex.smul_re,smul_eq_mul]; exact mul_nonneg (by norm_num) hx.1,
    by simp [Complex.smul_im,hx.2.symm]⟩

theorem pinching_complement (hs : S*S=1) :
    1-pinching P S = pinching (1-P) S := by
  unfold pinching
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hs,
    show 1-P+(1-S*P*S) = (1+1)-(P+S*P*S) by abel,smul_sub,← two_smul ℝ (1:Matrix I I ℂ),
    smul_smul]
  norm_num

omit [DecidableEq I] in
theorem pinching_rank (P S : Matrix I I ℂ) :
    (pinching P S).rank ≤ 2*P.rank := by
  have h : LinearMap.range (pinching P S).mulVecLin ≤
      LinearMap.range P.mulVecLin ⊔ LinearMap.range (S*P*S).mulVecLin := by
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,pinching,smul_mulVec_assoc,add_mulVec]
    apply Submodule.smul_of_tower_mem
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  have ht : (S*P*S).rank ≤ P.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [two_mul]
  exact (Submodule.finrank_mono h).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ht _))

theorem pinching_trace (hs : S*S=1) : (pinching P S).trace.re = P.trace.re := by
  unfold pinching
  rw [trace_smul,trace_add,trace_mul_comm (S*P) S,← Matrix.mul_assoc,hs,
    Matrix.one_mul,Complex.smul_re,Complex.add_re,smul_eq_mul]
  ring

def tail (hd : D.IsHermitian) (t : ℝ) : ℝ :=
  (∑ i, if t ≤ hd.eigenvalues i then (1:ℝ) else 0) / Fintype.card I

theorem tail_mean (hd : D.IsHermitian) (h₀ : D.PosSemidef) (h₁ : (1-D).PosSemidef) :
    (∫ t in (0:ℝ)..1, tail hd t) = matrixMean D := by
  unfold tail matrixMean
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finset_sum,spectral_trace hd]
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    simpa using threshold_integral (fun _ => 1) (h₀.eigenvalues_nonneg i)
      (spectral_upper hd h₁ i)
  exact fun i _ => threshold_integrable _

theorem tail_cap (hd : D.IsHermitian) {t : ℝ} (ht : 0 < t) :
    tail hd t ≤ (D.rank:ℝ) / Fintype.card I := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [hd.rank_eq_card_non_zero_eigs,Fintype.card_subtype,← sum_boole]
  refine sum_le_sum fun i _ => ?_
  split <;> split <;> try simp_all only [le_refl, zero_le_one, not_ne_iff] <;> linarith

theorem tail_range (hd : D.IsHermitian) (t : ℝ) : tail hd t ∈ Icc (0:ℝ) 1 := by
  unfold tail
  constructor
  · apply div_nonneg _ (by positivity)
    exact sum_nonneg fun _ _ => by split <;> norm_num
  apply le_trans _ (div_self_le_one (Fintype.card I : ℝ))
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using (sum_le_sum (s := (univ : Finset I))
    (f := fun i => if t ≤ hd.eigenvalues i then (1:ℝ) else 0)
    (g := fun _ => (1:ℝ)) (fun i _ => by dsimp only; split <;> norm_num))

theorem tail_antitone (hd : D.IsHermitian) : Antitone (tail hd) := by
  intro x z hx
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  split <;> split <;> first | norm_num; done | linarith

def reflected (hp : P.IsHermitian) (hi : P*P=P) (hs : S.IsHermitian) :=
  tail (pinching_psd (projection_psd hp hi) hs).1

theorem reflected_law (hp : P.IsHermitian) (hi : P*P=P)
    (hs : S.IsHermitian) (hu : S*S=1) :
    Law (matrixMean P) (reflected hp hi hs) := by
  refine ⟨fun t _ => tail_range _ t, (tail_antitone _).antitoneOn _,?_,?_⟩
  · unfold reflected
    rw [tail_mean _ (pinching_psd (projection_psd hp hi) hs) (by
      rw [pinching_complement hu]
      exact pinching_psd (projection_psd (isHermitian_one.sub hp)
        (complement_idempotent hi)) hs)]
    unfold matrixMean
    rw [pinching_trace hu]
  intro t ht
  refine (tail_cap _ ht.1).trans ?_
  unfold matrixMean
  rw [projection_trace_rank hp hi,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast pinching_rank P S

structure Line (P : Matrix I I ℂ) : Prop where
  hermitian : P.IsHermitian
  idem : P*P=P
  trace : P.trace.re = 1

omit [DecidableEq I] in
theorem Line.mean (hp : Line P) : matrixMean P = 1/(Fintype.card I:ℝ) := by
  rw [matrixMean,hp.trace]

theorem Line.rank (hp : Line P) : P.rank = 1 := by
  have h := projection_trace_rank hp.hermitian hp.idem
  rw [hp.trace] at h
  exact_mod_cast h.symm

theorem Line.law (hp : Line P) (hs : S.IsHermitian) (hu : S*S=1) :
    Law (1/(Fintype.card I:ℝ)) (reflected hp.hermitian hp.idem hs) := by
  rw [← hp.mean]
  exact reflected_law hp.hermitian hp.idem hs hu

theorem Line.obstruction (hp : Line P) (hs : S.IsHermitian) (hu : S*S=1)
    (hn : 2 ≤ Fintype.card I) :
    ratio (1/(Fintype.card I:ℝ)) * Mirror.h (1/(Fintype.card I:ℝ)) ≤
      Mirror.potential (reflected hp.hermitian hp.idem hs) := by
  have hn' : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hn0 : (0:ℝ) < Fintype.card I := by linarith
  exact continuous_lower (hp.law hs hu) ⟨by positivity,one_div_le_one_div_of_le
    (by norm_num) hn'⟩

end EffectiveMackeyGleason.Barrier
