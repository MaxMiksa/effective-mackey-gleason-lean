import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import EffectiveMackeyGleason.Compression
noncomputable section
namespace EMG.Compression
open Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

variable {I : Type*} [Fintype I]

def matrixMean (p : Matrix I I ℂ) : ℝ := p.trace.re / Fintype.card I

def cutEnergy (p : Matrix I I ℂ) (cut : I → Bool) : ℝ :=
  (∑ i, ∑ j, if cut i = true ∧ cut j = false then ‖p i j‖ ^ 2 else 0) /
    Fintype.card I

abbrev CutSide (cut : I → Bool) (b : Bool) := {i // cut i = b}

def cutBlock (p : Matrix I I ℂ) (cut : I → Bool) (b : Bool) :
    Matrix (CutSide cut b) (CutSide cut b) ℂ :=
  p.submatrix Subtype.val Subtype.val

def cutWeight (cut : I → Bool) (b : Bool) : ℝ :=
  (Fintype.card (CutSide cut b) : ℝ) / Fintype.card I

theorem cutEnergy_nonneg (p : Matrix I I ℂ) (cut : I → Bool) :
    0 ≤ cutEnergy p cut := by
  unfold cutEnergy
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

omit [Fintype I] in
theorem cutBlock_hermitian {p : Matrix I I ℂ} (hp : p.IsHermitian)
    (cut : I → Bool) (b : Bool) : (cutBlock p cut b).IsHermitian :=
  hp.submatrix _

theorem hermitian_square_diag {p : Matrix I I ℂ} (hp : p.IsHermitian) (i : I) :
    ((p * p) i i).re = ∑ j, ‖p i j‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← hp.apply j i, Complex.sq_norm]
  exact congrArg Complex.re (Complex.mul_conj _) |>.trans (Complex.ofReal_re _)

theorem cutSide_sum (cut : I → Bool) (b : Bool) (f : I → ℝ) :
    ∑ i : CutSide cut b, f i.val = ∑ i, if cut i = b then f i else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) f).symm

theorem cutSide_split (cut : I → Bool) (b : Bool) (f : I → ℝ) :
    (∑ i : CutSide cut b, f i.val) + (∑ i : CutSide cut (!b), f i.val) =
      ∑ i, f i := by
  rw [cutSide_sum, cutSide_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases b <;> cases h : cut i <;> simp

theorem cutSide_card (cut : I → Bool) :
    (Fintype.card (CutSide cut true) : ℝ) + Fintype.card (CutSide cut false) =
      Fintype.card I := by
  simpa using cutSide_split cut true (fun _ => 1)

theorem cutWeight_sum [Nonempty I] (cut : I → Bool) :
    cutWeight cut true + cutWeight cut false = 1 := by
  unfold cutWeight
  rw [← add_div, cutSide_card, div_self (by positivity)]

theorem cutBlock_trace (p : Matrix I I ℂ) (cut : I → Bool) :
    (cutBlock p cut true).trace.re + (cutBlock p cut false).trace.re = p.trace.re := by
  simp only [Matrix.trace, Complex.re_sum]
  exact cutSide_split cut true (fun i => (p i i).re)

theorem cutBlock_defect {p : Matrix I I ℂ} (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (b : Bool) :
    (cutBlock p cut b).trace.re - (cutBlock p cut b * cutBlock p cut b).trace.re =
      ∑ i : CutSide cut b, ∑ j : CutSide cut (!b), ‖p i.val j.val‖ ^ 2 := by
  simp only [Matrix.trace, Complex.re_sum, ← sum_sub_distrib, Matrix.diag_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [hermitian_square_diag (cutBlock_hermitian hp cut b)]
  have q := hermitian_square_diag hp i.val
  rw [hi, ← cutSide_split cut b] at q
  change (p i.val i.val).re - (∑ j : CutSide cut b, ‖p i.val j.val‖ ^ 2) = _
  rw [q, add_sub_cancel_left]

theorem cutEnergy_sum (p : Matrix I I ℂ) (cut : I → Bool) :
    cutEnergy p cut =
    (∑ i : CutSide cut true, ∑ j : CutSide cut false, ‖p i.val j.val‖ ^ 2) /
      Fintype.card I := by
  unfold cutEnergy
  congr 1
  rw [cutSide_sum cut true (fun i => ∑ j : CutSide cut false, ‖p i j.val‖ ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  rw [cutSide_sum cut false (fun j => ‖p i j‖ ^ 2)]
  cases hi : cut i <;> simp

theorem cutBlock_energy {p : Matrix I I ℂ} (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (b : Bool) :
    ((cutBlock p cut b).trace.re - (cutBlock p cut b * cutBlock p cut b).trace.re) /
      Fintype.card I = cutEnergy p cut := by
  rw [cutBlock_defect hp hi, cutEnergy_sum]
  cases b
  · rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hp.apply j.val i.val, norm_star]
  · rfl

variable [DecidableEq I] {p : Matrix I I ℂ}

theorem spectral_trace (hp : p.IsHermitian) :
    p.trace.re = ∑ i, hp.eigenvalues i := by
  have e := congrArg Matrix.trace hp.star_mul_self_mul_eq_diagonal
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← unitary.coe_star,
    unitary.coe_mul_star_self, Matrix.one_mul, trace_diagonal] at e
  rw [e, Complex.re_sum]
  rfl

theorem spectral_square_diag (hp : p.IsHermitian) :
    let u := hp.eigenvectorUnitary
    star u.val * (p * p) * u.val =
      diagonal (fun i => (hp.eigenvalues i : ℂ) * (hp.eigenvalues i : ℂ)) := by
    let u := hp.eigenvectorUnitary
    have hu := hp.star_mul_self_mul_eq_diagonal
    change star u.val * p * u.val = diagonal (fun i => (hp.eigenvalues i : ℂ)) at hu
    rw [← diagonal_mul_diagonal, ← hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (star u.val * p), ← unitary.coe_star, unitary.coe_mul_star_self,
      Matrix.mul_one, Matrix.mul_assoc _ p p]
    rfl

theorem spectral_square (hp : p.IsHermitian) :
    (p * p).trace.re = ∑ i, (hp.eigenvalues i) ^ 2 := by
  have e := congrArg Matrix.trace (spectral_square_diag hp)
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← unitary.coe_star,
    unitary.coe_mul_star_self, Matrix.one_mul, trace_diagonal] at e
  rw [e, Complex.re_sum]
  simp [pow_two]

theorem projection_trace_rank (hp : p.IsHermitian) (hi : p * p = p) :
    p.trace.re = p.rank := by
  classical
  have q := spectral_square_diag hp
  dsimp only at q
  rw [hi, hp.star_mul_self_mul_eq_diagonal] at q
  rw [spectral_trace hp, hp.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    ← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  have e : (hp.eigenvalues i : ℂ) = hp.eigenvalues i * (hp.eigenvalues i : ℂ) :=
    congrFun (diagonal_injective q) i
  rw [← Complex.ofReal_mul, Complex.ofReal_inj] at e
  split
  · next h => exact mul_left_cancel₀ h (by rw [mul_one]; exact e.symm)
  · next h => exact not_ne_iff.mp h

omit [DecidableEq I] in
theorem projection_psd (hp : p.IsHermitian) (hi : p * p = p) : p.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self p
  rwa [hp.eq, hi] at h

theorem complement_idempotent (hi : p * p = p) : (1-p) * (1-p) = 1-p := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]

theorem cutBlock_rank (p : Matrix I I ℂ) (cut : I → Bool) (b : Bool) :
    (cutBlock p cut b).rank ≤ p.rank := by
  let e : CutSide cut b → I := Subtype.val
  have q : cutBlock p cut b =
      (1 : Matrix I I ℂ).submatrix e id * p * (1 : Matrix I I ℂ).submatrix id e := by
    unfold cutBlock
    conv_lhs => rw [← Matrix.one_mul p, ← Matrix.mul_one (1 * p),
      submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
  rw [q]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [Fintype I] in
theorem cutBlock_complement (p : Matrix I I ℂ) (cut : I → Bool) (b : Bool) :
    cutBlock (1-p) cut b = 1 - cutBlock p cut b := by
  unfold cutBlock
  rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_one _ Subtype.val_injective]

theorem spectral_complement (hp : p.IsHermitian) :
    let u := hp.eigenvectorUnitary
    star u.val * (1-p) * u.val = diagonal (fun i => ((1 - hp.eigenvalues i : ℝ) : ℂ)) := by
  dsimp only
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, unitary.coe_star_mul_self,
    hp.star_mul_self_mul_eq_diagonal, ← diagonal_one, diagonal_sub]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  rfl

theorem spectral_complement_rank (hp : p.IsHermitian) :
    Fintype.card {i // hp.eigenvalues i ≠ 1} ≤ (1-p).rank := by
  classical
  have q := spectral_complement hp
  dsimp only at q
  have e := (rank_mul_le_left (star hp.eigenvectorUnitary.val * (1-p))
    hp.eigenvectorUnitary.val).trans (rank_mul_le_right _ _)
  rw [q, rank_diagonal] at e
  let f : {i // hp.eigenvalues i ≠ 1} → {i // ((1 - hp.eigenvalues i : ℝ) : ℂ) ≠ 0} :=
    fun i => ⟨i.val, Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm i.property))⟩
  exact (Fintype.card_le_of_injective f (fun _ _ h =>
    Subtype.ext (by have e' := congrArg Subtype.val h; exact e'))).trans e

theorem spectral_upper (hp : p.IsHermitian) (hc : (1-p).PosSemidef) (i : I) :
    hp.eigenvalues i ≤ 1 := by
  have e := hc.conjTranspose_mul_mul_same hp.eigenvectorUnitary.val
  rw [← Matrix.star_eq_conjTranspose, spectral_complement hp] at e
  have q := (posSemidef_diagonal_iff.mp e i).1
  exact sub_nonneg.mp q

def spectralTail (hp : p.IsHermitian) (cut : I → Bool) (b : Bool) (t : ℝ) : ℝ :=
  (∑ i, if t ≤ (cutBlock_hermitian hp cut b).eigenvalues i then (1 : ℝ) else 0) /
    Fintype.card (CutSide cut b)

theorem spectralTail_antitone (hp : p.IsHermitian) (cut : I → Bool) (b : Bool) :
    Antitone (spectralTail hp cut b) := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => ?_
  split <;> split <;> norm_num
  linarith

theorem spectralTail_range (hp : p.IsHermitian) (cut : I → Bool) (b : Bool) (t : ℝ) :
    0 ≤ spectralTail hp cut b t ∧ spectralTail hp cut b t ≤ 1 := by
  unfold spectralTail
  constructor
  · apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun _ _ => by split <;> norm_num
  · apply le_trans _ (div_self_le_one (Fintype.card (CutSide cut b) : ℝ))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa using (sum_le_sum (s := (univ : Finset (CutSide cut b)))
      (f := fun i => if t ≤ (cutBlock_hermitian hp cut b).eigenvalues i then (1 : ℝ) else 0)
      (g := fun _ => (1 : ℝ)) (fun i _ => by dsimp only; split <;> norm_num))

theorem cutBlock_spectrum (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (b : Bool) (i : CutSide cut b) :
    0 ≤ (cutBlock_hermitian hp cut b).eigenvalues i ∧
      (cutBlock_hermitian hp cut b).eigenvalues i ≤ 1 := by
  refine ⟨((projection_psd hp hi).submatrix (fun j : CutSide cut b => j.val)).eigenvalues_nonneg i,
    spectral_upper _ ?_ i⟩
  rw [← cutBlock_complement]
  exact (projection_psd (isHermitian_one.sub hp) (complement_idempotent hi)).submatrix _

theorem matrixMean_range [Nonempty I] (hp : p.IsHermitian) (hi : p * p = p) :
    0 ≤ matrixMean p ∧ matrixMean p ≤ 1 := by
  unfold matrixMean
  rw [projection_trace_rank hp hi]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast rank_le_card_width p)⟩

theorem tail_rank (hp : p.IsHermitian) (cut : I → Bool) (b : Bool) {t : ℝ}
    (ht : 0 < t) :
    spectralTail hp cut b t ≤ (p.rank : ℝ) / Fintype.card (CutSide cut b) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (Nat.cast_le.mpr (cutBlock_rank p cut b))
  rw [(cutBlock_hermitian hp cut b).rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    ← sum_boole]
  refine sum_le_sum fun i _ => ?_
  split <;> split <;> try simp_all only [le_refl, zero_le_one, not_ne_iff] <;> linarith

theorem tail_complement_rank (hp : p.IsHermitian) (cut : I → Bool) (b : Bool) {t : ℝ}
    (ht : t ≤ 1) (hb : 0 < (Fintype.card (CutSide cut b) : ℝ)) :
    1 - spectralTail hp cut b t ≤ ((1-p).rank : ℝ) / Fintype.card (CutSide cut b) := by
  unfold spectralTail
  nth_rw 1 [← div_self hb.ne']
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hb.le
  have q := cutBlock_rank (1-p) cut b
  rw [cutBlock_complement] at q
  apply le_trans _ (Nat.cast_le.mpr ((spectral_complement_rank
    (cutBlock_hermitian hp cut b)).trans q))
  rw [Fintype.card_subtype (fun i => (cutBlock_hermitian hp cut b).eigenvalues i ≠ 1), ← sum_boole,
    show (Fintype.card (CutSide cut b) : ℝ) = ∑ _ : CutSide cut b, (1 : ℝ) by simp,
    ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  split <;> split <;> norm_num at *
  linarith

omit [DecidableEq I] in
theorem cutSide_pos [Nonempty I] {cut : I → Bool} {b : Bool}
    (hb : 1/3 ≤ cutWeight cut b) : 0 < (Fintype.card (CutSide cut b) : ℝ) := by
  unfold cutWeight at hb
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  linarith [(le_div_iff₀ hn).mp hb]

omit [DecidableEq I] in
theorem cut_rank_ratio [Nonempty I] {cut : I → Bool} {b : Bool}
    (hb : 1/3 ≤ cutWeight cut b) (k : ℕ) :
    (k : ℝ) / Fintype.card (CutSide cut b) ≤ 3 * (k / (Fintype.card I : ℝ)) := by
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ (cutSide_pos hb) hn]
  unfold cutWeight at hb
  nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp hb) (Nat.cast_nonneg k)]

theorem spectralTail_support [Nonempty I] (hp : p.IsHermitian) (hi : p * p = p)
    (cut : I → Bool) (b : Bool) (hb : 1/3 ≤ cutWeight cut b) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) :
    spectralTail hp cut b t ≤ 3 * matrixMean p ∧
      1 - spectralTail hp cut b t ≤ 3 * (1 - matrixMean p) := by
  constructor
  · unfold matrixMean
    rw [projection_trace_rank hp hi]
    exact (tail_rank hp cut b ht).trans (cut_rank_ratio hb _)
  · apply (tail_complement_rank hp cut b ht' (cutSide_pos hb)).trans
    apply (cut_rank_ratio hb _).trans
    rw [← projection_trace_rank (isHermitian_one.sub hp) (complement_idempotent hi),
      trace_sub, trace_one, Complex.sub_re, Complex.natCast_re, sub_div,
      div_self (by positivity)]
    exact le_rfl

def offDiagEnergy (p : Matrix I I ℂ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else ‖p i j‖ ^ 2) / Fintype.card I

def diagVariance (p : Matrix I I ℂ) : ℝ :=
  (∑ i, ((p i i).re - matrixMean p)^2) / Fintype.card I

omit [Fintype I] [DecidableEq I] in
theorem hermitian_diag_norm (hp : p.IsHermitian) (i : I) :
    ‖p i i‖ ^ 2 = (p i i).re ^ 2 := by
  have hi := congrArg Complex.im (hp.apply i i)
  rw [Complex.star_def, Complex.conj_im] at hi
  have hz : (p i i).im = 0 := by linarith
  rw [Complex.sq_norm, Complex.normSq_apply, hz]
  ring

theorem offDiag_row (hp : p.IsHermitian) (hi : p * p = p) (i : I) :
    (∑ j, if i = j then 0 else ‖p i j‖ ^ 2) =
      (p i i).re * (1 - (p i i).re) := by
  have e : (∑ j, if i = j then 0 else ‖p i j‖ ^ 2) +
      (∑ j, if i = j then ‖p i j‖ ^ 2 else 0) = ((p * p) i i).re := by
    rw [← sum_add_distrib, hermitian_square_diag hp]
    exact sum_congr rfl fun j _ => by split <;> simp
  rw [hi, sum_ite_eq, if_pos (mem_univ _), hermitian_diag_norm hp] at e
  linarith

theorem offDiag_sum (hp : p.IsHermitian) (hi : p * p = p) :
    (∑ i, ∑ j, if i = j then 0 else ‖p i j‖ ^ 2) =
      p.trace.re - ∑ i, (p i i).re ^ 2 := by
  rw [Matrix.trace, Complex.re_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [offDiag_row hp hi, Matrix.diag_apply]
  ring

omit [DecidableEq I] in
theorem diagVariance_eq [Nonempty I] (p : Matrix I I ℂ) :
    diagVariance p = (∑ i, (p i i).re ^ 2) / Fintype.card I - matrixMean p ^ 2 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have e : (∑ i, (p i i).re) = p.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    rfl
  unfold diagVariance
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, e,
    sum_const, card_univ, nsmul_eq_mul]
  unfold matrixMean
  field_simp
  ring

theorem offDiag_variance [Nonempty I] (hp : p.IsHermitian) (hi : p * p = p) :
    offDiagEnergy p + diagVariance p = matrixMean p * (1 - matrixMean p) := by
  rw [diagVariance_eq, offDiagEnergy, offDiag_sum hp hi, sub_div]
  unfold matrixMean
  ring

def cutProj (cut : I → Bool) (b : Bool) : Matrix I I ℂ :=
  diagonal (fun i => if cut i = b then 1 else 0)

omit [Fintype I] in
theorem cutProj_hermitian (cut : I → Bool) (b : Bool) : (cutProj cut b).IsHermitian := by
  unfold IsHermitian cutProj
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [diagonal_apply, hij, Ne.symm hij]

theorem cutProj_mul_self (cut : I → Bool) (b : Bool) :
    cutProj cut b * cutProj cut b = cutProj cut b := by
  unfold cutProj
  rw [diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  split <;> simp

omit [Fintype I] in
theorem cutProj_add (cut : I → Bool) :
    cutProj cut true + cutProj cut false = 1 := by
  unfold cutProj
  rw [diagonal_add, ← diagonal_one]
  apply congrArg diagonal
  funext i
  cases cut i <;> simp

theorem cutProj_apply (p : Matrix I I ℂ) (cut : I → Bool) (a b : Bool) (i j : I) :
    (cutProj cut a * p * cutProj cut b) i j =
      if cut i = a ∧ cut j = b then p i j else 0 := by
  unfold cutProj
  rw [mul_diagonal, diagonal_mul]
  by_cases h : cut i = a <;> by_cases k : cut j = b <;> simp [h,k]

theorem cutEnergy_trace (hp : p.IsHermitian) (cut : I → Bool) :
    matrixMean (cutProj cut true * p * cutProj cut false * p * cutProj cut true) =
      cutEnergy p cut := by
  unfold matrixMean cutEnergy
  congr 1
  rw [Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_assoc _ p (cutProj cut true), Matrix.mul_apply,
    Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [cutProj_apply, show (p * cutProj cut true) j i =
      p j i * (if cut i = true then 1 else 0) from mul_diagonal _ _ _ _]
  split
  · next h =>
      rw [if_pos h.1, mul_one, ← hp.apply j i, Complex.sq_norm]
      exact congrArg Complex.re (Complex.mul_conj _) |>.trans (Complex.ofReal_re _)
  · simp

end EMG.Compression
end
