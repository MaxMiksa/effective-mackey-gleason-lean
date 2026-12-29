import EffectiveMackeyGleason.Moments
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace EMG.Compression
open MeasureTheory Set

/-- The spectral projection at the threshold includes its eigenspace. -/
def factorTail (μ : Bool → Measure ℝ) (b : Bool) (t : ℝ) : ℝ :=
  (μ b).real (Ici t)

def factorAverage (w : Bool → ℝ) (μ : Bool → Measure ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  w true * (∫ t in (0 : ℝ)..1, F (factorTail μ true t) t) +
  w false * (∫ t in (0 : ℝ)..1, F (factorTail μ false t) t)

def factorVariance (w : Bool → ℝ) (μ : Bool → Measure ℝ) (r : ℝ) : ℝ :=
  factorAverage w μ (fun R _ => (R-r)^2)

def factorMoment (w : Bool → ℝ) (μ : Bool → Measure ℝ) : ℝ :=
  factorAverage w μ (fun R _ => h R)

def factorMesh (w : Bool → ℝ) (μ : Bool → Measure ℝ) (n : ℕ) : ℝ :=
  w true * tailMesh (factorTail μ true) n +
  w false * tailMesh (factorTail μ false) n

/-- Child distributions are normalized within each corner. The rank inequalities
and both trace identities use the parent normalization. -/
structure FactorSpectralData (w : Bool → ℝ) (μ : Bool → Measure ℝ) (r d : ℝ) : Prop where
  total : w true + w false = 1
  balance : ∀ b, 1/3 ≤ w b
  support : ∀ b, ∀ᵐ x ∂μ b, x ∈ Icc (0 : ℝ) 1
  rank : ∀ b, w b * (μ b).real (Ioi 0) ≤ r
  corank : ∀ b, w b * (μ b).real (Iio 1) ≤ 1-r
  mean : w true * (∫ x, x ∂μ true) + w false * (∫ x, x ∂μ false) = r
  defect : w true * (∫ x, x - x^2 ∂μ true) +
    w false * (∫ x, x - x^2 ∂μ false) = 2*d

/-- Fubini on the subgraph of the threshold test, allowing signed kernels. -/
theorem factor_layer_cake (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t * ν.real (Ici t)) =
      ∫ x, (∫ t in (0 : ℝ)..x, f t) ∂ν := by
  let F : ℝ → ℝ → ℝ := fun t x => f t * (if t ≤ x then 1 else 0)
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 1)).prod ν) := by
    have hu : Integrable f (volume.restrict (Ioc 0 1)) := hf.1
    have h := (hu.mul_prod (integrable_const (μ := ν) (1 : ℝ))).indicator
      (measurableSet_le measurable_fst measurable_snd)
    have he : Function.uncurry F = {z : ℝ × ℝ | z.1 ≤ z.2}.indicator
        (fun z => f z.1 * 1) := by
      ext z
      by_cases hz : z.1 ≤ z.2 <;> simp [Function.uncurry, F, Set.indicator, hz]
    rw [he]
    exact h
  have hF (t : ℝ) : (∫ x, F t x ∂ν) = f t * ν.real (Ici t) := by
    unfold F
    rw [integral_const_mul, ← integral_indicator_one measurableSet_Ici]
    rfl
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ t in Ioc (0 : ℝ) 1, ∫ x, F t x ∂ν := by simp only [hF]
    _ = ∫ x, (∫ t in Ioc (0 : ℝ) 1, F t x) ∂ν := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact threshold_integral f hx.1 hx.2

variable {w : Bool → ℝ} {μ : Bool → Measure ℝ} {r d : ℝ}

theorem factorWeight_nonneg (D : FactorSpectralData w μ r d) (b : Bool) :
    0 ≤ w b := by linarith [D.balance b]

variable [∀ b, IsProbabilityMeasure (μ b)]

theorem factorTail_antitone (μ : Bool → Measure ℝ) [∀ b, IsProbabilityMeasure (μ b)]
    (b : Bool) : Antitone (factorTail μ b) := by
  intro s t hst
  exact measureReal_mono (Ici_subset_Ici.mpr hst)

theorem factorTail_range (μ : Bool → Measure ℝ) [∀ b, IsProbabilityMeasure (μ b)]
    (b : Bool) (t : ℝ) : 0 ≤ factorTail μ b t ∧ factorTail μ b t ≤ 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  exact (measureReal_mono (μ := μ b) (subset_univ (Ici t))).trans (by simp)

theorem factorTail_support (D : FactorSpectralData w μ r d) (b : Bool)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    factorTail μ b t ≤ 3*r ∧ 1-factorTail μ b t ≤ 3*(1-r) := by
  have hl : factorTail μ b t ≤ (μ b).real (Ioi 0) :=
    measureReal_mono (fun _ hx => ht.trans_le hx)
  have hu : 1-factorTail μ b t ≤ (μ b).real (Iio 1) := by
    have q := measureReal_mono (μ := μ b) (Iio_subset_Iio ht')
    rw [← compl_Ici, measureReal_compl measurableSet_Ici] at q
    simpa [factorTail] using q
  constructor
  · linarith only [hl, D.rank b, mul_le_mul_of_nonneg_right (D.balance b)
      (measureReal_nonneg (μ := μ b) (s := Ioi 0))]
  · linarith only [hu, D.corank b, mul_le_mul_of_nonneg_right (D.balance b)
      (measureReal_nonneg (μ := μ b) (s := Iio 1))]

theorem factorTail_mean (D : FactorSpectralData w μ r d) (b : Bool) :
    (∫ t in (0 : ℝ)..1, factorTail μ b t) = ∫ x, x ∂μ b := by
  simpa [factorTail, intervalIntegral.integral_const] using
    factor_layer_cake (μ b) (D.support b) (fun _ => 1) intervalIntegrable_const

theorem factorTail_corr (D : FactorSpectralData w μ r d) (b : Bool) (z : ℝ) :
    (∫ t in (0 : ℝ)..1, (1-2*t)*(factorTail μ b t-z)) = ∫ x, x-x^2 ∂μ b := by
  have hc : Continuous (fun t : ℝ => 1 - 2*t) := by fun_prop
  simp only [mul_sub ((1 : ℝ) - 2 * _)]
  rw [intervalIntegral.integral_sub
    ((factorTail_antitone μ b).intervalIntegrable.continuousOn_mul hc.continuousOn)
    ((hc.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const]
  unfold factorTail
  rw [factor_layer_cake _ (D.support b) _ (hc.intervalIntegrable _ _)]
  simp only [linear_integral, one_pow, sub_self, zero_mul, sub_zero]

theorem factor_mean (D : FactorSpectralData w μ r d) :
    factorAverage w μ (fun R _ => R) = r := by
  unfold factorAverage
  rw [factorTail_mean D, factorTail_mean D, D.mean]

theorem factor_correlation (D : FactorSpectralData w μ r d) (z : ℝ) :
    factorAverage w μ (fun R t => (1-2*t)*(R-z)) = 2*d := by
  unfold factorAverage
  rw [factorTail_corr D, factorTail_corr D, D.defect]

theorem factor_momentLaw (D : FactorSpectralData w μ r d) :
    MomentLaw r d (factorVariance w μ r) (factorMoment w μ) := by
  intro a b c e f test
  have q := fun g => mul_nonneg (factorWeight_nonneg D g)
    (child_affine (factorTail_antitone μ g) (factorTail_range μ g)
      r a b c e f (by
        intro t ht
        obtain ⟨l,u⟩ := factorTail_range μ g t
        obtain ⟨j,k⟩ := factorTail_support D g ht.1 ht.2.le
        exact test _ _ l u j k ht.1.le ht.2.le))
  have m := factor_mean D
  have z := factor_correlation D r
  unfold factorVariance factorMoment factorAverage
  unfold factorAverage at m z
  linarith only [q true, q false, congrArg (fun x => a*x) D.total,
    congrArg (fun x => b*x) m, congrArg (fun x => c*x) z]

theorem factor_variance (D : FactorSpectralData w μ r d) :
    4*d^2 ≤ factorVariance w μ r :=
  variance (factor_momentLaw D)

theorem factor_mesh (μ : Bool → Measure ℝ) [∀ b, IsProbabilityMeasure (μ b)]
    (hw : ∀ b, 0 ≤ w b) (total : w true + w false = 1) {n : ℕ} (hn : 0 < n) :
    factorMesh w μ n ≤ factorMoment w μ + 1/n := by
  have q := fun b => mul_le_mul_of_nonneg_left
    (tailMesh_bound (factorTail_antitone μ b) (factorTail_range μ b) hn) (hw b)
  unfold factorMesh factorMoment factorAverage
  linarith only [q true, q false, congrArg (fun x : ℝ => x * (1/n)) total]

theorem factor_mesh_of_data (D : FactorSpectralData w μ r d) {n : ℕ} (hn : 0 < n) :
    factorMesh w μ n ≤ factorMoment w μ + 1/n :=
  factor_mesh μ (factorWeight_nonneg D) D.total hn

omit [∀ b, IsProbabilityMeasure (μ b)] in
theorem factor_probability (D : FactorSpectralData w μ r d) : 0 ≤ r ∧ r ≤ 1 := by
  have l := mul_nonneg (factorWeight_nonneg D true)
    (measureReal_nonneg (μ := μ true) (s := Ioi 0))
  have u := mul_nonneg (factorWeight_nonneg D true)
    (measureReal_nonneg (μ := μ true) (s := Iio 1))
  exact ⟨l.trans (D.rank true), sub_nonneg.mp (u.trans (D.corank true))⟩

omit [∀ b, IsProbabilityMeasure (μ b)] in
theorem factor_energy_nonneg (D : FactorSpectralData w μ r d) : 0 ≤ d := by
  have q (b : Bool) : 0 ≤ w b * (∫ x, x-x^2 ∂μ b) := by
    apply mul_nonneg (factorWeight_nonneg D b)
    apply integral_nonneg_of_ae
    filter_upwards [D.support b] with x hx
    exact sub_nonneg.mpr (by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
  linarith only [q true, q false, D.defect]

theorem factor_defect_integral (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1) :
    (∫ x, x-x^2 ∂ν) = (∫ x, x ∂ν) - ∫ x, x^2 ∂ν := by
  apply integral_sub
  · apply (integrable_const (μ := ν) (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [hs] with x hx
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  · apply (integrable_const (μ := ν) (1 : ℝ)).mono'
      (show Measurable (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    nlinarith only [hx.1, hx.2]

/-- The two trace functions are measured in the parent corner. -/
theorem factor_data_of_traces (A B : Bool → ℝ)
    (total : w true + w false = 1) (balance : ∀ b, 1/3 ≤ w b)
    (support : ∀ b, ∀ᵐ x ∂μ b, x ∈ Icc (0 : ℝ) 1)
    (rank : ∀ b, w b * (μ b).real (Ioi 0) ≤ r)
    (corank : ∀ b, w b * (μ b).real (Iio 1) ≤ 1-r)
    (first : ∀ b, w b * (∫ x, x ∂μ b) = A b)
    (second : ∀ b, w b * (∫ x, x^2 ∂μ b) = B b)
    (split : A true + A false = r) (cross : ∀ b, A b - B b = d) :
    FactorSpectralData w μ r d := by
  refine ⟨total, balance, support, rank, corank, ?_, ?_⟩
  · rw [first, first, split]
  · simp only [factor_defect_integral _ (support _), mul_sub, first, second, cross]
    ring

variable {A : Type*} [Ring A]

theorem factor_corner_trace (τ : A →+ ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    {e : A} (he : e*e = e) (p : A) : τ (e*p*e) = τ (e*p) := by
  rw [cyc, ← mul_assoc, he]

theorem factor_trace_split (τ : A →+ ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    {e f : A} (he : e*e = e) (hf : f*f = f) (hs : e+f = 1) (p : A) :
    τ (e*p*e) + τ (f*p*f) = τ p := by
  rw [factor_corner_trace τ cyc he, factor_corner_trace τ cyc hf,
    ← map_add, ← add_mul, hs, one_mul]

theorem factor_corner_defect {e f p : A} (he : e*e = e) (hp : p*p = p)
    (hs : e+f = 1) : e*p*e - (e*p*e)^2 = e*p*f*p*e := by
  have q : (e*p*e)^2 = e*p*e*p*e := by
    rw [sq, ← mul_assoc, ← mul_assoc, mul_assoc (e*p) e e, he]
  rw [q, sub_eq_iff_eq_add, ← add_mul, ← add_mul, ← mul_add, add_comm f e, hs,
    mul_one, mul_assoc e p p, hp]

theorem factor_cross_symm (τ : A →+ ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    {e f : A} (he : e*e = e) (hf : f*f = f) (p : A) :
    τ (f*p*e*p*f) = τ (e*p*f*p*e) := by
  rw [cyc _ f, ← mul_assoc, ← mul_assoc, ← mul_assoc, hf,
    cyc _ e, ← mul_assoc, ← mul_assoc, ← mul_assoc, he,
    mul_assoc (f*p) e p, mul_assoc (e*p) f p, cyc (f*p)]

/-- Normalization and cyclicity account for the parent trace and both
cross terms. Only support dimensions and the first two spectral moments
of each corner need to be identified. -/
theorem factor_data_of_corners (τ : A →+ ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (unit : τ 1 = 1) (g : Bool → A) (p : A) (hp : p*p = p)
    (hg : ∀ b, g b * g b = g b) (hs : g true + g false = 1)
    (balance : ∀ b, 1/3 ≤ τ (g b))
    (support : ∀ b, ∀ᵐ x ∂μ b, x ∈ Icc (0 : ℝ) 1)
    (rank : ∀ b, τ (g b) * (μ b).real (Ioi 0) ≤ τ p)
    (corank : ∀ b, τ (g b) * (μ b).real (Iio 1) ≤ τ (1-p))
    (first : ∀ b, τ (g b) * (∫ x, x ∂μ b) = τ (g b*p*g b))
    (second : ∀ b, τ (g b) * (∫ x, x^2 ∂μ b) = τ ((g b*p*g b)^2)) :
    FactorSpectralData (fun b => τ (g b)) μ (τ p)
      (τ (g true*p*g false*p*g true)) := by
  have total : τ (g true) + τ (g false) = 1 := by rw [← map_add, hs, unit]
  refine factor_data_of_traces (fun b => τ (g b*p*g b)) (fun b => τ ((g b*p*g b)^2))
    total balance support rank (fun b => ?_) first second
    (factor_trace_split τ cyc (hg true) (hg false) hs p) ?_
  · simpa only [map_sub, unit] using corank b
  · intro b
    rw [← map_sub]
    cases b
    · rw [factor_corner_defect (hg false) hp ((add_comm _ _).trans hs),
        factor_cross_symm τ cyc (hg true) (hg false)]
    · rw [factor_corner_defect (hg true) hp hs]

omit [∀ b, IsProbabilityMeasure (μ b)] in
/-- The half-line convention and the closed spectral interval agree, including
any mass at the upper endpoint. -/
theorem factorTail_interval (D : FactorSpectralData w μ r d) (b : Bool) (t : ℝ) :
    factorTail μ b t = (μ b).real (Icc t 1) := by
  have hs : Ici t =ᵐ[μ b] Icc t 1 := by
    filter_upwards [D.support b] with x hx
    exact propext ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩
  unfold factorTail Measure.real
  rw [measure_congr hs]

theorem factorMesh_split {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (w : Bool → ℝ) (ν : ι → Bool → Measure ℝ) (n : ℕ) :
    (∑ i ∈ s, a i * factorMesh w (ν i) n) =
      w true * (∑ i ∈ s, a i * tailMesh (factorTail (ν i) true) n) +
      w false * (∑ i ∈ s, a i * tailMesh (factorTail (ν i) false) n) := by
  simp only [factorMesh, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A common cut on a finite family of scalar spectral distributions. -/
theorem factor_compression {ι : Type*} {s : Finset ι} {a x y : ι → ℝ}
    {ν : ι → Bool → Measure ℝ} [∀ i b, IsProbabilityMeasure (ν i b)]
    (ha : ∀ i ∈ s, 0 ≤ a i) (mass : ∑ i ∈ s, a i ≤ 8)
    (data : ∀ i ∈ s, FactorSpectralData w (ν i) (x i) (y i))
    (cut : 64*rho ≤ ∑ i ∈ s, a i*h (x i) →
      ((∑ i ∈ s, a i*h (x i))-16*rho)/64 ≤
        ∑ i ∈ s, a i/(h (x i)+rho)*y i) :
    (∑ i ∈ s, a i * factorMesh w (ν i) (2^256)) ≤
      (1-gamma)*(∑ i ∈ s, a i*h (x i)) + 64*rho + 8/grid := by
  refine compression (V := fun i => factorVariance w (ν i) (x i))
    (M := fun i => factorMoment w (ν i)) ha mass
    (fun i hi => factor_probability (data i hi))
    (fun i hi => factor_momentLaw (data i hi)) ?_ cut
  intro i hi
  have e : ((2^256 : ℕ) : ℝ) = grid := by rw [Nat.cast_pow, Nat.cast_ofNat, grid]
  have q := factor_mesh_of_data (data i hi) (show 0 < (2^256 : ℕ) by positivity)
  rw [e] at q
  exact q

theorem tailMesh_eq_Ico (R : ℝ → ℝ) (n : ℕ) :
    tailMesh R n = (∑ j ∈ Finset.Ico 1 n, h (R (j / (n : ℝ)))) / n := by
  cases n with
  | zero => simp [tailMesh]
  | succ n =>
    unfold tailMesh
    rw [Finset.sum_range_succ, if_neg (lt_irrefl _),
      show h 0 = 0 by simp [h], add_zero]
    congr 1
    refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_Ico.mpr ⟨Nat.succ_pos i, Nat.succ_lt_succ (Finset.mem_range.mp hi)⟩
    · exact fun _ _ _ _ h => Nat.succ.inj h
    · intro j hj
      obtain ⟨l,u⟩ := Finset.mem_Ico.mp hj
      exact ⟨j-1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel l⟩
    · intro i hi
      simp only [if_pos (Nat.succ_lt_succ (Finset.mem_range.mp hi)), Nat.cast_add, Nat.cast_one]

omit [∀ b, IsProbabilityMeasure (μ b)] in
theorem factor_child_grid (D : FactorSpectralData w μ r d) (b : Bool) (n : ℕ) :
    tailMesh (factorTail μ b) n =
      (∑ j ∈ Finset.Ico 1 n, h ((μ b).real (Icc (j / (n : ℝ)) 1))) / n := by
  rw [tailMesh_eq_Ico]
  simp only [factorTail_interval D]

end EMG.Compression
end
