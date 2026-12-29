import EffectiveMackeyGleason.MatrixTrace
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace EMG.Compression
open MeasureTheory Matrix Finset
open scoped Interval

theorem threshold_integral (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∫ t in (0 : ℝ)..1, f t * (if t ≤ x then 1 else 0)) = ∫ t in (0 : ℝ)..x, f t := by
  have e : (fun t => f t * (if t ≤ x then 1 else 0)) = (Set.Iic x).indicator f := by
    ext t
    by_cases ht : t ≤ x <;> simp [Set.indicator, ht]
  rw [e, intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iic,
    Set.Ioc_inter_Iic, min_eq_right hx', intervalIntegral.integral_of_le hx]

theorem threshold_integrable (x : ℝ) :
    IntervalIntegrable (fun t => if t ≤ x then (1 : ℝ) else 0) volume 0 1 := by
  apply Antitone.intervalIntegrable
  intro t s hts
  by_cases h : s ≤ x
  · simp [h, hts.trans h]
  · simp [h]
    split <;> norm_num

theorem linear_integral (x : ℝ) :
    (∫ t in (0 : ℝ)..x, 1 - 2*t) = x - x^2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun t : ℝ => 2*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp only [id_eq, integral_id, smul_eq_mul]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {p : Matrix I I ℂ}

def spectralAverage (hp : p.IsHermitian) (cut : I → Bool) (F : ℝ → ℝ → ℝ) : ℝ :=
  cutWeight cut true * (∫ t in (0 : ℝ)..1, F (spectralTail hp cut true t) t) +
  cutWeight cut false * (∫ t in (0 : ℝ)..1, F (spectralTail hp cut false t) t)

def spectralVariance (hp : p.IsHermitian) (cut : I → Bool) : ℝ :=
  spectralAverage hp cut (fun R _ => (R - matrixMean p)^2)

def spectralMoment (hp : p.IsHermitian) (cut : I → Bool) : ℝ :=
  spectralAverage hp cut (fun R _ => h R)

def tailMesh (R : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range n, h (if j+1 < n then R (((j:ℝ)+1)/n) else 0)) / n

def spectralMesh (hp : p.IsHermitian) (cut : I → Bool) (n : ℕ) : ℝ :=
  cutWeight cut true * tailMesh (spectralTail hp cut true) n +
  cutWeight cut false * tailMesh (spectralTail hp cut false) n

theorem spectralTail_integral (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (b : Bool) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t * spectralTail hp cut b t) =
      (∑ i, ∫ t in (0 : ℝ)..(cutBlock_hermitian hp cut b).eigenvalues i, f t) /
        Fintype.card (CutSide cut b) := by
  unfold spectralTail
  simp only [← mul_div_assoc, mul_sum]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum]
  · congr 1
    exact sum_congr rfl fun i _ => threshold_integral f
      (cutBlock_spectrum hp hi cut b i).1 (cutBlock_spectrum hp hi cut b i).2
  · exact fun i _ => (threshold_integrable _).continuousOn_mul hf.continuousOn

theorem spectralTail_mean (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (b : Bool) :
    (∫ t in (0 : ℝ)..1, spectralTail hp cut b t) =
      (cutBlock p cut b).trace.re / Fintype.card (CutSide cut b) := by
  rw [spectral_trace (cutBlock_hermitian hp cut b)]
  simpa [intervalIntegral.integral_const] using
    spectralTail_integral hp hi cut b (fun _ => 1) continuous_const

theorem spectralTail_corr (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (b : Bool) (r : ℝ) :
    (∫ t in (0 : ℝ)..1, (1-2*t)*(spectralTail hp cut b t - r)) =
      ((cutBlock p cut b).trace.re - (cutBlock p cut b * cutBlock p cut b).trace.re) /
        Fintype.card (CutSide cut b) := by
  have hc : Continuous (fun t : ℝ => 1 - 2*t) := by fun_prop
  simp only [mul_sub ((1 : ℝ) - 2 * _)]
  rw [intervalIntegral.integral_sub
    ((spectralTail_antitone hp cut b).intervalIntegrable.continuousOn_mul hc.continuousOn)
    ((hc.mul continuous_const).intervalIntegrable _ _),
    spectralTail_integral hp hi cut b _ hc, intervalIntegral.integral_mul_const,
    spectral_trace (cutBlock_hermitian hp cut b), spectral_square (cutBlock_hermitian hp cut b)]
  simp only [linear_integral, sum_sub_distrib]
  ring

variable [Nonempty I]

omit [DecidableEq I] in
theorem cutWeight_normalize {cut : I → Bool} {b : Bool} (hb : 1/3 ≤ cutWeight cut b)
    (x : ℝ) :
    cutWeight cut b * (x / Fintype.card (CutSide cut b)) = x / Fintype.card I := by
  have hpos := cutSide_pos hb
  unfold cutWeight
  field_simp
  ring

theorem spectral_mean (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (balanced : ∀ b, 1/3 ≤ cutWeight cut b) :
    spectralAverage hp cut (fun R _ => R) = matrixMean p := by
  unfold spectralAverage
  simp only [spectralTail_mean hp hi, cutWeight_normalize (balanced _)]
  rw [← add_div, cutBlock_trace]
  rfl

theorem spectral_correlation (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (balanced : ∀ b, 1/3 ≤ cutWeight cut b) (r : ℝ) :
    spectralAverage hp cut (fun R t => (1-2*t)*(R-r)) = 2 * cutEnergy p cut := by
  unfold spectralAverage
  simp only [spectralTail_corr hp hi, cutWeight_normalize (balanced _),
    cutBlock_energy hp hi]
  ring

theorem tail_comp_integrable {R : ℝ → ℝ} (hR : Antitone R)
    (hr : ∀ t, 0 ≤ R t ∧ R t ≤ 1) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun t => f (R t)) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    hf.norm.continuousOn
  rw [intervalIntegrable_iff]
  apply (integrableOn_const (s := Ι a b) (C := C) (μ := volume) |>.mpr (Or.inr measure_Ioc_lt_top)).mono'
  · exact (hf.measurable.comp hR.measurable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => hC ⟨R t, hr t, rfl⟩

theorem h_continuous : Continuous h := by
  unfold h
  fun_prop

theorem child_affine {R : ℝ → ℝ} (hR : Antitone R)
    (hr : ∀ t, 0 ≤ R t ∧ R t ≤ 1) (r a b c e f : ℝ)
    (test : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ a+b*R t+c*((1-2*t)*(R t-r))+e*(R t-r)^2+f*h (R t)) :
    0 ≤ a+b*(∫ t in (0 : ℝ)..1, R t) +
      c*(∫ t in (0 : ℝ)..1, (1-2*t)*(R t-r)) +
      e*(∫ t in (0 : ℝ)..1, (R t-r)^2) + f*(∫ t in (0 : ℝ)..1, h (R t)) := by
  have h₁ : IntervalIntegrable R volume 0 1 := hR.intervalIntegrable
  have h₂ : IntervalIntegrable (fun t => (1-2*t)*(R t-r)) volume 0 1 :=
    (h₁.sub intervalIntegrable_const).continuousOn_mul (by fun_prop)
  have h₃ : IntervalIntegrable (fun t => (R t-r)^2) volume 0 1 :=
    tail_comp_integrable hR hr (f := fun x => (x-r)^2) (by fun_prop) _ _
  have h₄ := tail_comp_integrable hR hr h_continuous 0 1
  have s := (intervalIntegrable_const (c := a)).add (h₁.const_mul b)
  have u := s.add (h₂.const_mul c)
  have v := u.add (h₃.const_mul e)
  have q := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_const (c := (0 : ℝ))) (v.add (h₄.const_mul f)) test
  rw [intervalIntegral.integral_add v (h₄.const_mul f),
    intervalIntegral.integral_add u (h₃.const_mul e),
    intervalIntegral.integral_add s (h₂.const_mul c),
    intervalIntegral.integral_add intervalIntegrable_const (h₁.const_mul b)] at q
  simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, one_smul] using q

theorem matrix_momentLaw (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (balanced : ∀ b, 1/3 ≤ cutWeight cut b) :
    MomentLaw (matrixMean p) (cutEnergy p cut) (spectralVariance hp cut)
      (spectralMoment hp cut) := by
  intro a b c e f test
  have q := fun g => mul_nonneg
    (show 0 ≤ cutWeight cut g by unfold cutWeight; positivity)
    (child_affine (spectralTail_antitone hp cut g) (spectralTail_range hp cut g)
      (matrixMean p) a b c e f (by
        intro t ht
        obtain ⟨l,u⟩ := spectralTail_range hp cut g t
        obtain ⟨j,k⟩ := spectralTail_support hp hi cut g (balanced g) ht.1 ht.2.le
        exact test _ _ l u j k ht.1.le ht.2.le))
  have m := spectral_mean hp hi cut balanced
  have z := spectral_correlation hp hi cut balanced (matrixMean p)
  unfold spectralVariance spectralMoment spectralAverage
  unfold spectralAverage at m z
  linarith only [q true, q false, congrArg (fun x => a*x) (cutWeight_sum cut),
    congrArg (fun x => b*x) m, congrArg (fun x => c*x) z]

theorem matrix_variance (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (balanced : ∀ b, 1/3 ≤ cutWeight cut b) :
    4 * cutEnergy p cut ^ 2 ≤ spectralVariance hp cut :=
  variance (matrix_momentLaw hp hi cut balanced)

theorem tailMesh_bound {R : ℝ → ℝ} (hR : Antitone R)
    (hr : ∀ t, 0 ≤ R t ∧ R t ≤ 1) {n : ℕ} (hn : 0 < n) :
    tailMesh R n ≤ (∫ t in (0 : ℝ)..1, h (R t)) + 1/n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let x : ℕ → ℝ := fun i => (i : ℝ)/n
  let S : ℕ → ℝ := fun i => if i < n then R (x i) else 0
  let y : ℕ → ℝ := fun i => n * ∫ t in x i..x (i+1), h (R t)
  have hint := tail_comp_integrable hR hr h_continuous
  have hs : ∀ i ≤ n, 0 ≤ S i ∧ S i ≤ 1 := by
    intro i _
    unfold S
    split
    · exact hr _
    · norm_num
  have hm : ∀ i < n, ∀ c : ℝ, (∀ t, S (i+1) ≤ t → t ≤ S i → c ≤ h t) → c ≤ y i := by
    intro i hi c hc
    have hx : x i ≤ x (i+1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hn'.le
    have q := intervalIntegral.integral_mono_on hx (intervalIntegrable_const (c := c))
      (hint _ _) (by
        intro t ht
        apply hc
        · unfold S
          split
          · exact hR ht.2
          · exact (hr _).1
        · simpa only [S, if_pos hi] using hR ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at q
    have he : x (i+1) - x i = 1 / (n : ℝ) := by
      simp [x, add_div]
    rw [he, one_div, inv_mul_le_iff₀ hn'] at q
    exact q
  have hy : (∑ i ∈ range n, y i) / n = ∫ t in (0 : ℝ)..1, h (R t) := by
    unfold y
    rw [← mul_sum, intervalIntegral.sum_integral_adjacent_intervals
      (a := x) (n := n) (fun _ _ => hint _ _)]
    simp [x, hn'.ne']
  have q := grid_error hn' hs hm
  rw [hy] at q
  simpa only [tailMesh, S, x, Nat.cast_add, Nat.cast_one] using q

theorem matrix_mesh (hp : p.IsHermitian) (cut : I → Bool) {n : ℕ} (hn : 0 < n) :
    spectralMesh hp cut n ≤ spectralMoment hp cut + 1/n := by
  have q := fun b => mul_le_mul_of_nonneg_left
    (tailMesh_bound (spectralTail_antitone hp cut b) (spectralTail_range hp cut b) hn)
    (show 0 ≤ cutWeight cut b by unfold cutWeight; positivity)
  unfold spectralMesh spectralMoment spectralAverage
  linarith only [q true, q false, congrArg (fun x : ℝ => x * (1/n)) (cutWeight_sum cut)]

end EMG.Compression
end
