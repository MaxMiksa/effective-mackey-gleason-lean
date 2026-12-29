import EffectiveMackeyGleason.CodebookSpectral

noncomputable section
namespace EMG.Codebook
open Matrix Equiv Finset
open EffectiveMackeyGleason.Matching (Mat weight_pos)
open EMG.Compression (matrixMean)
open EMG.Reflected (count strict)
open EffectiveMackeyGleason.Mirror (moment)
variable {n : ℕ}

theorem profile_bounds [NeZero n] {p : Mat n} (hp : p.IsHermitian) (e : p*p=p)
    (σ : Perm (Fin n)) (s : Signs n) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    profile hp σ s t ≤ 2 * matrixMean p ∧
    1 - profile hp σ s t ≤ 2 * (1 - matrixMean p) := by
  have l := (spectral_law hp e σ s).1
  have a := l.reflection t ht
  have b : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have c := (l.inclusion (1-t) b).trans (l.range (1-t) (Set.Ioo_subset_Icc_self b)).2
  have d : 0 ≤ count strict (pinched_star hp σ s).eigenvalues (1-t) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun i _ => by unfold strict; split <;> norm_num
  constructor <;> linarith

theorem profile_mean [NeZero n] {p : Mat n} (hp : p.IsHermitian) (e : p*p=p)
    (σ : Perm (Fin n)) (s : Signs n) :
    (∫ t in (0:ℝ)..1, profile hp σ s t) = matrixMean p :=
  (spectral_law hp e σ s).1.mean

theorem select_avg {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a, avg f ≤ f a := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ f univ_nonempty
  exact ⟨a,(avg_le (g := fun _ => f a) (fun i => ha i (mem_univ i))).trans_eq
    (avg_const _)⟩

/-- Select one admissible cut for a nonnegative weighted table. -/
theorem common_cut (hn : 124 ≤ n) {ι : Type} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ι → Mat n)
    (hp : ∀ i, (p i).IsHermitian) (e : ∀ i, p i * p i = p i) :
    ∃ E : Mat n, E.IsHermitian ∧ E*E=E ∧ E.rank % 3 = 0 ∧ E.rank ≤ 3*(n/5) ∧
      20/41 * (∑ i, w i * (matrixMean (p i) * (1 - matrixMean (p i)))) ≤
        2 * ∑ i, w i * distance (p i) E := by
  let F := fun (σ : Perm (Fin n)) (s : Signs n) =>
    ∑ i, w i * distance (p i) (negative σ s)
  obtain ⟨σ,hσ⟩ := select_avg (fun σ => avg (F σ))
  obtain ⟨s,hs⟩ := select_avg (F σ)
  obtain ⟨a,b⟩ := negative_rank hn σ s
  refine ⟨negative σ s,negative_star σ s,negative_sq σ s,a,b,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hσ.trans hs) (by norm_num : (0:ℝ) ≤ 2))
  unfold F
  simp only [avg_sum,avg_mul,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (20/41:ℝ), mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (matched_gain hn (hp i) (e i)) (hw i)

end EMG.Codebook
