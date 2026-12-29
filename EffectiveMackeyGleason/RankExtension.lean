import EffectiveMackeyGleason.FinitePlane
import EffectiveMackeyGleason.RealizeSpectral
import EffectiveMackeyGleason.MatrixTrace

noncomputable section
namespace EMG.FinitePlane

open Operator Finset
open scoped Matrix.L2OpNorm

variable {n : ℕ}

/-- Real diagonal coordinates in a fixed orthonormal basis. -/
def diagonalMap (u : unitary (Mat n)) : (Fin n → ℝ) →ₗ[ℝ] sa (Mat n) :=
  (Realize.calcReal u).codRestrict (sa (Mat n)) fun a => by
    change star (Realize.functional u (fun i => (a i : ℂ))) =
      Realize.functional u (fun i => (a i : ℂ))
    rw [← map_star]
    congr 1
    funext i
    simp

def coordinateMask (s : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ s then 1 else 0

/-- The projection onto the columns of a unitary indexed by a finite set. -/
def columnProjection (u : unitary (Mat n)) (s : Finset (Fin n)) : Proj (Mat n) :=
  ⟨diagonalMap u (coordinateMask s), (Realize.indicator u (coordinateMask s)
    (fun i => by unfold coordinateMask; split <;> simp)).property⟩

theorem columnProjection_empty (u : unitary (Mat n)) :
    columnProjection u ∅ = zeroProj (Mat n) := by
  apply Subtype.ext
  change diagonalMap u (coordinateMask ∅) = 0
  rw [show (coordinateMask ∅ : Fin n → ℝ) = 0 by ext; simp [coordinateMask], map_zero]

theorem columnProjection_insert (u : unitary (Mat n)) {s : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ s) :
    (columnProjection u (insert i s)).val =
      (columnProjection u {i}).val + (columnProjection u s).val := by
  change diagonalMap u _ = diagonalMap u _ + diagonalMap u _
  rw [← map_add]
  congr 1
  funext j
  by_cases e : j = i
  · subst j
    simp [coordinateMask, hi]
  · simp [coordinateMask, e]

theorem columnProjection_orthogonal (u : unitary (Mat n)) {s : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ s) :
    (columnProjection u {i}).val.val * (columnProjection u s).val.val = 0 := by
  change Realize.functional u (fun j => (coordinateMask {i} j : ℂ)) *
    Realize.functional u (fun j => (coordinateMask s j : ℂ)) = 0
  rw [← map_mul, ← map_zero (Realize.functional u)]
  congr 1
  funext j
  by_cases e : j = i
  · subst j
    simp [coordinateMask, hi]
  · simp [coordinateMask, e]

theorem columnProjection_ray {a : Mat n} (ha : a.IsHermitian) (i : Fin n) :
    (columnProjection ha.eigenvectorUnitary {i}).val.val = ray (ha.eigenvectorBasis i) := by
  let u := ha.eigenvectorUnitary.val
  change u * Matrix.diagonal (fun j => (coordinateMask {i} j : ℂ)) * star u = _
  ext j k : 2
  rw [Matrix.mul_apply]
  rw [sum_eq_single i]
  · simp [Matrix.mul_diagonal, coordinateMask, Matrix.star_apply, u,
      Matrix.IsHermitian.eigenvectorUnitary_apply, ray]
  · intro l _ hl
    simp [Matrix.mul_diagonal, coordinateMask, hl]
  · simp

theorem projection_coordinates (p : Proj (Mat n)) :
    ∃ (a : Mat n) (ha : a.IsHermitian) (s : Finset (Fin n)),
      p = columnProjection ha.eigenvectorUnitary s := by
  have hp : p.val.val.IsHermitian := p.property.1
  let s := univ.filter fun i => hp.eigenvalues i ≠ 0
  have e : hp.eigenvalues = coordinateMask s := by
    have q := Compression.spectral_square_diag hp
    dsimp only at q
    rw [p.property.2, hp.star_mul_self_mul_eq_diagonal] at q
    funext i
    have eq : (hp.eigenvalues i : ℂ) = hp.eigenvalues i * (hp.eigenvalues i : ℂ) :=
      congrFun (Matrix.diagonal_injective q) i
    rw [← Complex.ofReal_mul, Complex.ofReal_inj] at eq
    by_cases h : hp.eigenvalues i = 0
    · simp [coordinateMask, s, h]
    · simp only [coordinateMask, s, mem_filter, mem_univ, true_and, if_pos h]
      exact mul_left_cancel₀ h (by rw [mul_one]; exact eq.symm)
  refine ⟨p.val.val, hp, s, Subtype.ext (Subtype.ext ?_)⟩
  change p.val.val = Realize.calcReal hp.eigenvectorUnitary (coordinateMask s)
  rw [← e, Realize.spectral_rep]

variable {f : Proj (Mat n) → ℝ} {B ε r C : ℝ} {φ : sa (Mat n) →L[ℝ] ℝ}

/-- Each new column costs at most one line error and one binary defect. -/
theorem column_bound (d : Datum f B ε) (h : LineFit f φ r)
    {a : Mat n} (ha : a.IsHermitian) (s : Finset (Fin n)) :
    |f (columnProjection ha.eigenvectorUnitary s) -
      φ (columnProjection ha.eigenvectorUnitary s).val| ≤ (s.card : ℝ) * (r + ε) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [columnProjection_empty, d.zero]
    change |(0 : ℝ) - φ 0| ≤ _
    simp
  | @insert i s hi ih =>
    let u := ha.eigenvectorUnitary
    let p := columnProjection u {i}
    let q := columnProjection u s
    let t := columnProjection u (insert i s)
    have e : t.val = p.val + q.val := columnProjection_insert u hi
    have defect := d.binary p q t (columnProjection_orthogonal u hi) e
    have line := h (ha.eigenvectorBasis i) (ha.eigenvectorBasis.norm_eq_one i) p
      (columnProjection_ray ha i)
    change |f q - φ q.val| ≤ _ at ih
    change |f t - φ t.val| ≤ _
    rw [e, map_add, card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one]
    calc
      _ = |(f t - f p - f q) + (f p - φ p.val) + (f q - φ q.val)| := by
        congr 1
        ring
      _ ≤ ε + r + (s.card : ℝ) * (r + ε) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add defect line)) ih)
      _ = _ := by ring

theorem rank_bound (d : Datum f B ε) (hr : 0 ≤ r) (h : LineFit f φ r) :
    ∀ p : Proj (Mat n), |f p - φ p.val| ≤ (n : ℝ) * (r + ε) := by
  intro p
  obtain ⟨a, ha, s, e⟩ := projection_coordinates p
  rw [e]
  have hs : s.card ≤ n := by simpa using card_le_univ s
  exact (column_bound d h ha s).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (add_nonneg hr d.error))

/-- A bound on subset sums controls the total variation of the coordinates. -/
theorem coordinate_variation {w : Fin n → ℝ} {K : ℝ}
    (h : ∀ s : Finset (Fin n), |∑ i ∈ s, w i| ≤ K) :
    ∑ i, |w i| ≤ 2 * K := by
  let s := univ.filter fun i => 0 ≤ w i
  have pos : ∑ i ∈ s, |w i| = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2
  have neg : ∑ i ∈ sᶜ, |w i| = -(∑ i ∈ sᶜ, w i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge ?_)
    exact fun he => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, he⟩)
  rw [← sum_add_sum_compl s (fun i => |w i|), pos, neg, two_mul]
  exact add_le_add (le_trans (le_abs_self _) (h s)) (le_trans (neg_le_abs _) (h sᶜ))

theorem coordinate_estimate (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) {K : ℝ}
    (h : ∀ s, |L (coordinateMask s)| ≤ K)
    (a : Fin n → ℝ) {b : ℝ} (hb : 0 ≤ b) (ha : ∀ i, |a i| ≤ b) :
    |L a| ≤ 2 * K * b := by
  let w := fun i : Fin n => L (coordinateMask {i})
  have hw (s : Finset (Fin n)) : |∑ i ∈ s, w i| ≤ K := by
    have e : ∑ i ∈ s, coordinateMask {i} = coordinateMask s := by
      funext j
      simp [sum_apply, coordinateMask]
    change |∑ i ∈ s, L (coordinateMask {i})| ≤ K
    rw [← map_sum, e]
    exact h s
  have expand : a = ∑ i, a i • coordinateMask {i} := by
    funext j
    simp [sum_apply, coordinateMask]
  calc
    |L a| = |∑ i, a i * w i| := by
      conv_lhs => rw [expand, map_sum]
      simp only [map_smul, smul_eq_mul, w]
    _ ≤ ∑ i, |a i * w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i| * b := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
    _ ≤ 2 * K * b := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (coordinate_variation hw) hb

/-- A uniform estimate on projections bounds the norm on the self-adjoint space. -/
theorem projection_norm_bound {K : ℝ} (h : ∀ p : Proj (Mat n), |φ p.val| ≤ K) :
    ‖φ‖ ≤ 2 * K := by
  have hk := (abs_nonneg _).trans (h (zeroProj (Mat n)))
  apply φ.opNorm_le_bound (by positivity)
  intro a
  have ha : a.val.IsHermitian := a.property
  let u := ha.eigenvectorUnitary
  have e : diagonalMap u ha.eigenvalues = a :=
    Subtype.ext (Realize.spectral_rep ha)
  have le (i : Fin n) : |ha.eigenvalues i| ≤ ‖a‖ := by
    letI : Nonempty (Fin n) := ⟨i⟩
    rw [← Real.norm_eq_abs]
    exact spectrum.norm_le_norm_of_mem (ha.eigenvalues_mem_spectrum_real i)
  rw [Real.norm_eq_abs]
  calc
    |φ a| = |φ (diagonalMap u ha.eigenvalues)| := by rw [e]
    _ ≤ 2 * K * ‖a‖ :=
      coordinate_estimate (φ.toLinearMap.comp (diagonalMap u))
        (fun s => h (columnProjection u s)) _ (norm_nonneg a) le

theorem norm_bound (d : Datum f B ε)
    (h : ∀ p : Proj (Mat n), |f p - φ p.val| ≤ C) :
    ‖φ‖ ≤ 2 * (B + C) := by
  apply projection_norm_bound
  intro p
  calc
    |φ p.val| = |f p - (f p - φ p.val)| := by rw [sub_sub_cancel]
    _ ≤ B + C := (abs_sub _ _).trans (add_le_add (d.bound p) (h p))

end EMG.FinitePlane
