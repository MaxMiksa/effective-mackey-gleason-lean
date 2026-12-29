import EffectiveMackeyGleason.BarrierExamples

open Matrix MeasureTheory Set
open scoped Matrix
noncomputable section
namespace EffectiveMackeyGleason.Barrier
open EMG.Compression (threshold_integral spectral_square_diag matrixMean spectral_trace)
open Mirror (h potential)

variable {I : Type*} [Fintype I] [DecidableEq I] {i j : I} {D : Matrix I I ℂ}

/-- The transposition exchanges the two lines and fixes their orthogonal complement. -/
def exchange (i j : I) : Matrix I I ℂ := 1 - (axis i + axis j) + swap i j

theorem exchange_hermitian (i j : I) : (exchange i j).IsHermitian :=
  (isHermitian_one.sub ((axis_line i).hermitian.add (axis_line j).hermitian)).add
    (swap_hermitian i j)

theorem exchange_square (hij : i ≠ j) : exchange i j * exchange i j = 1 := by
  obtain ⟨a,b,c,d⟩ := plane_products hij
  let U := axis i + axis j
  have hu : (1-U)*(1-U) = 1-U := EMG.Compression.complement_idempotent a
  have hv : (1-U)*swap i j = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,b,sub_self]
  have hw : swap i j*(1-U) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,c,sub_self]
  change (1-U+swap i j)*(1-U+swap i j) = 1
  rw [Matrix.add_mul,Matrix.mul_add,hu,hv,Matrix.mul_add,hw,d,add_zero,zero_add]
  exact sub_add_cancel _ _

theorem exchange_axis (hij : i ≠ j) : exchange i j * axis i * exchange i j = axis j := by
  have he : exchange i j * axis i = stdBasisMatrix j i 1 := by
    simp [exchange,axis,swap,Matrix.add_mul,Matrix.sub_mul,hij,hij.symm]
  rw [he]
  simp [exchange,axis,swap,Matrix.mul_add,Matrix.mul_sub,hij,hij.symm]

theorem exchange_pinching (hij : i ≠ j) :
    pinching (axis i) (exchange i j) * pinching (axis i) (exchange i j) =
      (1/2:ℝ) • pinching (axis i) (exchange i j) := by
  unfold pinching
  rw [exchange_axis hij,smul_mul_assoc,mul_smul_comm,(plane_products hij).1]

theorem half_spectrum (hd : D.IsHermitian) (he : D*D = (1/2:ℝ) • D) (k : I) :
    hd.eigenvalues k = 0 ∨ hd.eigenvalues k = 1/2 := by
  have e := spectral_square_diag hd
  dsimp only at e
  rw [he,mul_smul_comm,smul_mul_assoc,hd.star_mul_self_mul_eq_diagonal,
    ← diagonal_smul] at e
  have q : (1/2:ℝ) • (hd.eigenvalues k : ℂ) =
      (hd.eigenvalues k : ℂ) * (hd.eigenvalues k : ℂ) :=
    congrFun (diagonal_injective e) k
  rw [← Complex.ofReal_mul] at q
  have q' := congrArg Complex.re q
  rw [Complex.smul_re,Complex.ofReal_re,Complex.ofReal_re,smul_eq_mul] at q'
  exact mul_eq_zero.mp (show hd.eigenvalues k * (hd.eigenvalues k - 1/2) = 0 by
    linarith) |>.imp_right sub_eq_zero.mp

theorem half_tail (hd : D.IsHermitian) (he : D*D = (1/2:ℝ) • D)
    {t : ℝ} (ht : 0 < t) :
    tail hd t = if t ≤ 1/2 then 2*matrixMean D else 0 := by
  unfold tail matrixMean
  split
  · next h =>
    rw [spectral_trace hd,← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rcases half_spectrum hd he k with e|e
    · simp [e,not_le.mpr ht]
    · rw [e,if_pos h]; norm_num
  · next h =>
    rw [Finset.sum_eq_zero,zero_div]
    intro k _
    apply if_neg
    rcases half_spectrum hd he k with e|e <;> linarith

theorem half_potential (hd : D.IsHermitian) (he : D*D = (1/2:ℝ) • D) :
    potential (tail hd) = h (2*matrixMean D)/2 := by
  unfold potential
  calc
    _ = ∫ t in (0:ℝ)..1, h (2*matrixMean D) * (if t ≤ 1/2 then 1 else 0) := by
      apply intervalIntegral.integral_congr_ae
      rw [Set.uIoc_of_le zero_le_one]
      filter_upwards with t ht
      rw [half_tail hd he ht.1]
      split
      · rw [mul_one]
      · norm_num [h,Mirror.power,Real.zero_rpow]
    _ = _ := by
      rw [threshold_integral (fun _ => h (2*matrixMean D)) (by norm_num) (by norm_num),
        intervalIntegral.integral_const,smul_eq_mul]
      ring

theorem exchange_attains (hij : i ≠ j) :
    cost potential (axis_line i) (exchange_hermitian i j) =
      h (2*(1/(Fintype.card I:ℝ)))/2 := by
  unfold cost reflected
  rw [half_potential _ (exchange_pinching hij)]
  unfold matrixMean
  rw [pinching_trace (exchange_square hij),(axis_line i).trace]

/-- Exact optimum for a repeated coordinate line, not for general tables. -/
theorem optimal_line (hij : i ≠ j) (hn : 2 ≤ Fintype.card I) :
    IsLeast {x : ℝ | ∃ S : Matrix I I ℂ, ∃ hs : S.IsHermitian, S*S=1 ∧
      cost potential (axis_line i) hs = x}
      (ratio (1/(Fintype.card I:ℝ))*h (1/(Fintype.card I:ℝ))) := by
  have hn' : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hn0 : (0:ℝ) < Fintype.card I := by linarith
  constructor
  · exact ⟨_,exchange_hermitian i j,exchange_square hij,
      (exchange_attains hij).trans (ratio_eq ⟨by positivity,
        one_div_le_one_div_of_le (by norm_num) hn'⟩).symm⟩
  rintro _ ⟨S,hs,hu,rfl⟩
  exact (axis_line i).obstruction hs hu hn

end EffectiveMackeyGleason.Barrier
