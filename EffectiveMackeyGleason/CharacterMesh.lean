import EffectiveMackeyGleason.SpectralLaw

noncomputable section
namespace EMG.Compression
open MeasureTheory Set

/-- At a jump the value of a threshold under a character need not equal
the mass of the closed half-line. -/
def TailSandwich (ν : Measure ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ t, ν.real (Ioi t) ≤ R t ∧ R t ≤ ν.real (Ici t)

def characterMesh (w : Bool → ℝ) (R : Bool → ℝ → ℝ) (n : ℕ) : ℝ :=
  w true * tailMesh (R true) n + w false * tailMesh (R false) n

variable {ν : Measure ℝ} {R : ℝ → ℝ}

theorem character_atoms_countable (ν : Measure ℝ) [SFinite ν] :
    Set.Countable {t : ℝ | 0 < ν {t}} :=
  Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id

theorem characterTail_eq_of_null (bounds : TailSandwich ν R) {t : ℝ}
    (ht : ν {t} = 0) : R t = ν.real (Ici t) := by
  obtain ⟨l,u⟩ := bounds t
  have q : ν.real (Ioi t) = ν.real (Ici t) := by
    unfold Measure.real
    rw [measure_congr (Ioi_ae_eq_Ici' ht)]
  exact le_antisymm u (q ▸ l)

theorem characterTail_ae [SFinite ν] (bounds : TailSandwich ν R) :
    R =ᵐ[volume] fun t => ν.real (Ici t) := by
  filter_upwards [(character_atoms_countable ν).ae_not_mem volume] with t ht
  exact characterTail_eq_of_null bounds (nonpos_iff_eq_zero.mp (not_lt.mp ht))

theorem characterTail_antitone [IsFiniteMeasure ν] (bounds : TailSandwich ν R) :
    Antitone R := by
  intro s t hst
  rcases hst.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (bounds t).2.trans ((measureReal_mono (s₁ := Ici t) (s₂ := Ioi s)
      (fun _ hx => h.trans_le hx)).trans (bounds s).1)

theorem characterTail_range [IsProbabilityMeasure ν] (bounds : TailSandwich ν R)
    (t : ℝ) : 0 ≤ R t ∧ R t ≤ 1 := by
  refine ⟨measureReal_nonneg.trans (bounds t).1, (bounds t).2.trans ?_⟩
  exact (measureReal_mono (μ := ν) (subset_univ (Ici t))).trans (by simp)

theorem character_integral [SFinite ν] (bounds : TailSandwich ν R) (F : ℝ → ℝ → ℝ)
    (a b : ℝ) :
    (∫ t in a..b, F (R t) t) = ∫ t in a..b, F (ν.real (Ici t)) t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [characterTail_ae bounds] with t ht
  intro _
  rw [ht]

/-- The mesh samples the actual values, even at atoms. Only the integral
on the right is replaced by the closed-tail integral. -/
theorem character_tailMesh [IsProbabilityMeasure ν] (bounds : TailSandwich ν R)
    {n : ℕ} (hn : 0 < n) :
    tailMesh R n ≤ (∫ t in (0 : ℝ)..1, h (ν.real (Ici t))) + 1/n := by
  rw [← character_integral bounds (fun x _ => h x)]
  exact tailMesh_bound (characterTail_antitone bounds) (characterTail_range bounds) hn

variable {w : Bool → ℝ} {μ : Bool → Measure ℝ} {T : Bool → ℝ → ℝ} {r d : ℝ}
  [∀ b, IsProbabilityMeasure (μ b)]

theorem character_mesh (hw : ∀ b, 0 ≤ w b) (total : w true + w false = 1)
    (bounds : ∀ b, TailSandwich (μ b) (T b)) {n : ℕ} (hn : 0 < n) :
    characterMesh w T n ≤ factorMoment w μ + 1/n := by
  have q := fun b => mul_le_mul_of_nonneg_left (character_tailMesh (bounds b) hn) (hw b)
  unfold characterMesh factorMoment factorAverage factorTail
  linarith only [q true, q false, congrArg (fun x : ℝ => x * (1/n)) total]

theorem character_mesh_of_data (D : FactorSpectralData w μ r d)
    (bounds : ∀ b, TailSandwich (μ b) (T b)) {n : ℕ} (hn : 0 < n) :
    characterMesh w T n ≤ factorMoment w μ + 1/n :=
  character_mesh (factorWeight_nonneg D) D.total bounds hn

theorem character_compression {ι : Type*} {s : Finset ι} {a x y : ι → ℝ}
    {ν : ι → Bool → Measure ℝ} [∀ i b, IsProbabilityMeasure (ν i b)]
    {R : ι → Bool → ℝ → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (mass : ∑ i ∈ s, a i ≤ 8)
    (data : ∀ i ∈ s, FactorSpectralData w (ν i) (x i) (y i))
    (bounds : ∀ i ∈ s, ∀ b, TailSandwich (ν i b) (R i b))
    (cut : 64*rho ≤ ∑ i ∈ s, a i*h (x i) →
      ((∑ i ∈ s, a i*h (x i))-16*rho)/64 ≤
        ∑ i ∈ s, a i/(h (x i)+rho)*y i) :
    (∑ i ∈ s, a i * characterMesh w (R i) (2^256)) ≤
      (1-gamma)*(∑ i ∈ s, a i*h (x i)) + 64*rho + 8/grid := by
  refine compression (V := fun i => factorVariance w (ν i) (x i))
    (M := fun i => factorMoment w (ν i)) ha mass
    (fun i hi => factor_probability (data i hi))
    (fun i hi => factor_momentLaw (data i hi)) ?_ cut
  intro i hi
  have e : ((2^256 : ℕ) : ℝ) = grid := by rw [Nat.cast_pow, Nat.cast_ofNat, grid]
  have q := character_mesh_of_data (data i hi) (bounds i hi)
    (show 0 < (2^256 : ℕ) by positivity)
  rw [e] at q
  exact q

def characterAverage (w : Bool → ℝ) (T : Bool → ℝ → ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  w true * (∫ t in (0 : ℝ)..1, F (T true t) t) +
  w false * (∫ t in (0 : ℝ)..1, F (T false t) t)

theorem characterAverage_eq (bounds : ∀ b, TailSandwich (μ b) (T b)) (F : ℝ → ℝ → ℝ) :
    characterAverage w T F = factorAverage w μ F := by
  unfold characterAverage factorAverage factorTail
  rw [character_integral (bounds true) F, character_integral (bounds false) F]

theorem character_momentLaw (D : FactorSpectralData w μ r d)
    (bounds : ∀ b, TailSandwich (μ b) (T b)) :
    MomentLaw r d (characterAverage w T (fun x _ => (x-r)^2))
      (characterAverage w T (fun x _ => h x)) := by
  rw [characterAverage_eq bounds, characterAverage_eq bounds]
  exact factor_momentLaw D

theorem characterMesh_split {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (w : Bool → ℝ) (R : ι → Bool → ℝ → ℝ) (n : ℕ) :
    (∑ i ∈ s, a i * characterMesh w (R i) n) =
      w true * (∑ i ∈ s, a i * tailMesh (R i true) n) +
      w false * (∑ i ∈ s, a i * tailMesh (R i false) n) := by
  simp only [characterMesh, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end EMG.Compression
end
