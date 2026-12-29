import EffectiveMackeyGleason.Equivalence

noncomputable section
namespace EMG
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → ℝ} {B C : ℝ} {S : Spectrum X}

/-- Zero pairs contribute zero, including in the zero space. -/
def quasiNorm (F : X → ℝ) : ℝ :=
  ⨆ p : X × X, |defect F p.1 p.2| / (‖p.1‖ + ‖p.2‖)

omit [NormedSpace ℝ X] in
theorem quasi_of_growth (h : Growth F B) :
    Quasi F (2 * max B 0) := by
  have H (x : X) := abs_le.mp ((h x).trans
    (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _)))
  intro x y
  have n := mul_le_mul_of_nonneg_left (norm_add_le x y) (le_max_right B 0)
  unfold defect
  exact abs_le.mpr ⟨by linarith [H x,H y,H (x+y)],by linarith [H x,H y,H (x+y)]⟩

omit [NormedSpace ℝ X] in
theorem ratio_bound (h : Quasi F C) (hc : 0 ≤ C) (p : X × X) :
    |defect F p.1 p.2| / (‖p.1‖ + ‖p.2‖) ≤ C := by
  rcases (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2)).eq_or_lt with z|a
  · rwa [← z,div_zero]
  · exact (div_le_iff₀ a).mpr (h _ _)

omit [NormedSpace ℝ X] in
theorem quasi_least (b : Growth F B) :
    IsLeast {q | 0 ≤ q ∧ Quasi F q} (quasiNorm F) := by
  let f := fun p : X × X => |defect F p.1 p.2| / (‖p.1‖ + ‖p.2‖)
  have bd : BddAbove (Set.range f) := by
    refine ⟨2 * max B 0, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact ratio_bound (quasi_of_growth b) (by positivity) p
  have lb (p : X × X) : f p ≤ quasiNorm F := le_ciSup bd p
  refine ⟨⟨by simpa [f] using lb (0,0),?_⟩,?_⟩
  · intro x y
    rcases (add_nonneg (norm_nonneg x) (norm_nonneg y)).eq_or_lt with z|a
    · have h := quasi_of_growth b x y
      rwa [← z,mul_zero] at h ⊢
    · exact (div_le_iff₀ a).mp (lb (x,y))
  · intro q h
    exact ciSup_le (ratio_bound h.2 h.1)

def optimalProjection (S : Spectrum X) := sInf {q | QG S q}
def optimalLinear (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  sInf {k | Kzero X k}

theorem optimal_comparison (l : LiftBound S C) (h : ∃ k, Kzero X k) :
    optimalProjection S ≤ C * optimalLinear X ∧
    optimalLinear X ≤ 6 + 4 * optimalProjection S := by
  have hq := (qg_iff_kzero l).mpr h
  have bq : BddBelow {q | QG S q} := ⟨0,fun _ h => h.1⟩
  have bk : BddBelow {k | Kzero X k} := ⟨0,fun _ h => h.1⟩
  constructor
  · rcases l.1.eq_or_lt with zero|pos
    · obtain ⟨k,hk⟩ := h
      have e := csInf_le bq (show C*k ∈ {q | QG S q} from qg_of_kzero l hk)
      simpa [← zero,optimalProjection] using e
    rw [mul_comm,← div_le_iff₀ pos]
    apply le_csInf (show {k | Kzero X k}.Nonempty from h)
    intro k hk
    rw [div_le_iff₀ pos,mul_comm]
    exact csInf_le bq (qg_of_kzero l hk)
  · rw [← sub_le_iff_le_add',mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    apply le_csInf (show {q | QG S q}.Nonempty from hq)
    intro q hq'
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),sub_le_iff_le_add']
    rw [mul_comm q]
    exact csInf_le bk (kzero_of_qg hq')

theorem family_equivalence {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (A : ∀ i, Spectrum (E i)) (l : ∀ i, LiftBound (A i) C) :
    (∃ Q, ∀ i, QG (A i) Q) ↔ ∃ K, ∀ i, Kzero (E i) K := by
  constructor
  · rintro ⟨Q,h⟩
    exact ⟨6+4*Q,fun i => kzero_of_qg (h i)⟩
  · rintro ⟨K,h⟩
    exact ⟨C*K,fun i => qg_of_kzero (l i) (h i)⟩

end EMG
