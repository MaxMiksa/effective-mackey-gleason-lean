import EffectiveMackeyGleason.RealizePrice
import EffectiveMackeyGleason.CornerPriceDigits

noncomputable section
namespace EMG.Realize
open CornerPrice Compression
open scoped Matrix.L2OpNorm

theorem scalar_digits {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃ β : ℕ → ℝ, (∀ k, β k = 0 ∨ β k = 1) ∧
      HasSum (fun k => CornerPrice.weight k • β k) r := by
  apply expansion (U := fun x => x ∈ Set.Icc (0:ℝ) 1)
    (S := fun x => x = 0 ∨ x = 1) hr
  · intro y hy
    rw [Real.norm_of_nonneg hy.1]
    exact hy.2
  · rintro y (rfl|rfl) <;> simp
  intro y hy
  obtain ⟨a,b⟩ := hy
  rcases le_total y (1/2) with h|h
  · exact ⟨0,2*y,Or.inl rfl,⟨by linarith,by linarith⟩,by rw [smul_eq_mul]; ring⟩
  · exact ⟨1,2*y-1,Or.inr rfl,⟨by linarith,by linarith⟩,by rw [smul_eq_mul]; ring⟩

variable {n : ℕ} [NeZero n] {ε E A : ℝ} {μ : Space n → ℝ}
  (F : LocalFits μ ε E A)

def anchor (μ : Space n → ℝ) : ℝ →L[ℝ] ℝ := μ 1 • ContinuousLinearMap.id ℝ ℝ

omit [NeZero n] in
theorem width_value (h0 : μ 0 = 0) (p : Point n) : |μ p.val| ≤ width F p := by
  have a := (width_spec F p).bound _ (inside_self p) _ (inside_zero p)
  have b := (width_spec F p).bound _ (inside_zero p) _ (inside_self p)
  simp only [h0,ContinuousLinearMap.zero_apply,sub_zero,zero_sub] at a b
  exact abs_le.mpr ⟨by linarith,a⟩

theorem digit_value (he : 0 ≤ ε) (h0 : μ 0 = 0) (p : Point n)
    {b : ℝ} (hb : b = 0 ∨ b = 1) :
    Digit (comparison F he) (fee F) (anchor μ) (μ p.val) (matrixMean p.val) b := by
  rcases hb with rfl|rfl
  · refine ⟨p,0,μ p.val,0,0,trivial,?_,?_,?_,?_,?_⟩
    · simp [comparison]
    · simpa using he
    · simpa using he
    · simp [he]
    · rw [sub_zero]
      exact width_value F h0 p
  · refine ⟨other p,μ p.val,0,μ (other p).val,μ 1,trivial,?_,?_,?_,?_,?_⟩
    · change fee F (matrixMean (other p).val) = _
      congr 1
      have h := split_mass (split_other p)
      rw [mean_full] at h
      linarith
    · simpa using he
    · have h := F.add p (other p) (split_other p).1
      rw [(split_other p).2] at h
      exact h
    · simp [anchor,he]
    · rw [zero_sub,abs_neg]
      exact width_value F h0 (other p)

theorem terminal_digits (he : 0 ≤ ε) (h0 : μ 0 = 0) (p : Point n) :
    ∃ β : ℕ → ℝ, HasSum (fun k => CornerPrice.weight k • β k) (matrixMean p.val) ∧
      ∀ k, Digit (comparison F he) (fee F) (anchor μ) (μ p.val) (matrixMean p.val) (β k) := by
  obtain ⟨β,b,s⟩ := scalar_digits (matrixMean_range p.property.1 p.property.2)
  exact ⟨β,s,fun k => digit_value F he h0 p (b k)⟩

theorem terminal_estimate (he : 0 ≤ ε) (h0 : μ 0 = 0) (p : Point n) :
    |μ p.val - μ 1 * matrixMean p.val| ≤
      4*F.d (full n)*matrixMean p.val*(1-matrixMean p.val) +
        (2*(E+A)+4*E+7*29+16)*ε := by
  obtain ⟨β,s,t⟩ := terminal_digits F he h0 p
  have k := binary_bound (comparison F he) (fee F) (anchor μ) s t
  simp only [fee,anchor,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul] at k
  linarith only [k]

end EMG.Realize
