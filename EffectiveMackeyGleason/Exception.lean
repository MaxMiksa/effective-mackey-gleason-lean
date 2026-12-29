import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace EMG.Exception
open Matrix Filter Topology

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- Orthogonal projections on the complex coordinate plane. -/
def Proj (P : M) : Prop := P.IsHermitian ∧ P * P = P

def E : M := !![1, 0; 0, 0]
def F : M := !![0, 0; 0, 1]

/-- On projections this is supported on the two coordinate lines. -/
def charge (P : M) : ℝ :=
  if P 0 1 = 0 then (P 0 0).re - (P 1 1).re else 0

theorem charge_zero : charge 0 = 0 := by simp [charge]
theorem charge_one : charge 1 = 0 := by simp [charge]
theorem charge_E : charge E = 1 := by simp [charge, E]
theorem charge_F : charge F = -1 := by simp [charge, F]

theorem complement : E + F = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [E, F, Matrix.one_apply]

theorem coordinate_orthogonal : E * F = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [E, F, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj_F : Proj F := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [F]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two]

theorem diagonal_entries {P : M} (hp : Proj P) (h : P 0 1 = 0) :
    (P 0 0 = 0 ∨ P 0 0 = 1) ∧ (P 1 1 = 0 ∨ P 1 1 = 1) := by
  have aux (z : ℂ) (hz : z * z = z) : z = 0 ∨ z = 1 := by
    have : z * (z - 1) = 0 := by rw [mul_sub, hz, mul_one, sub_self]
    simpa [mul_eq_zero, sub_eq_zero] using this
  constructor
  · apply aux
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h] using
      congrArg (fun A : M => A 0 0) hp.2
  · apply aux
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h] using
      congrArg (fun A : M => A 1 1) hp.2

theorem charge_bound {P : M} (hp : Proj P) : |charge P| ≤ 1 := by
  unfold charge
  split
  next h =>
    obtain ⟨ha, hb⟩ := diagonal_entries hp h
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [ha, hb]
  next => norm_num

theorem charge_support {P : M} (hp : Proj P) (hne : charge P ≠ 0) :
    P = E ∨ P = F := by
  by_cases h : P 0 1 = 0
  · have k : P 1 0 = 0 := by
      rw [← Matrix.IsHermitian.ext_iff.mp hp.1 1 0, h, star_zero]
    obtain ⟨ha, hb⟩ := diagonal_entries hp h
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · simp [charge, h, ha, hb] at hne
    · right
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [F, ha, hb, h, k]
    · left
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [E, ha, hb, h, k]
    · simp [charge, h, ha, hb] at hne
  · simp [charge, h] at hne

/-- A diagonal matrix commuting with a nondiagonal Hermitian matrix has
equal diagonal entries. Only the upper-right entry is needed here. -/
theorem charge_vanish {P Q : M} (hc : P * Q = Q * P) (hq : Q 0 1 ≠ 0) :
    charge P = 0 := by
  unfold charge
  split
  next h =>
    have a := congrArg (fun A : M => A 0 1) hc
    simp [Matrix.mul_apply, Fin.sum_univ_two, h] at a
    rw [mul_comm (Q 0 1)] at a
    rw [mul_right_cancel₀ hq a, sub_self]
  next => rfl

theorem commuting_add {P Q : M} (hc : P * Q = Q * P) :
    charge (P + Q) = charge P + charge Q := by
  by_cases h : P 0 1 = 0
  · by_cases k : Q 0 1 = 0
    · simp [charge, h, k]
      ring
    · rw [charge_vanish hc k]
      simp [charge, h, k]
  · have a : (P + Q) * P = P * (P + Q) := by rw [add_mul, mul_add, hc]
    rw [charge_vanish a h, charge_vanish hc.symm h]
    simp [charge, h]

theorem reverse_orthogonal {P Q : M} (hp : Proj P) (hq : Proj Q)
    (ho : P * Q = 0) : Q * P = 0 := by
  have a := congrArg Matrix.conjTranspose ho
  rw [Matrix.conjTranspose_mul, hp.1.eq, hq.1.eq, Matrix.conjTranspose_zero] at a
  exact a

theorem orthogonal_sum {P Q : M} (hp : Proj P) (hq : Proj Q)
    (ho : P * Q = 0) : Proj (P + Q) := by
  refine ⟨hp.1.add hq.1, ?_⟩
  rw [add_mul, mul_add, mul_add, hp.2, hq.2, ho, reverse_orthogonal hp hq ho,
    add_zero, zero_add]

theorem exact_add {P Q : M} (hp : Proj P) (hq : Proj Q)
    (ho : P * Q = 0) : charge (P + Q) = charge P + charge Q :=
  commuting_add (ho.trans (reverse_orthogonal hp hq ho).symm)

/-- Projection onto the line spanned by (1,t). -/
def line (t : ℝ) : M :=
  !![Complex.ofReal (1 / (1 + t^2)), Complex.ofReal (t / (1 + t^2));
     Complex.ofReal (t / (1 + t^2)), Complex.ofReal (t^2 / (1 + t^2))]

theorem denominator_pos (t : ℝ) : 0 < 1 + t^2 :=
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)

theorem proj_line (t : ℝ) : Proj (line t) := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [line]
  · have hn := (denominator_pos t).ne'
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [line, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk, Complex.ofReal_inj,
        ← Complex.ofReal_mul, ← Complex.ofReal_add] <;>
      field_simp <;> ring_nf
    simp

theorem line_zero : line 0 = E := by simp [line, E]

theorem proj_E : Proj E := line_zero ▸ proj_line 0

theorem charge_line {t : ℝ} (ht : t ≠ 0) : charge (line t) = 0 := by
  have h : line t 0 1 ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero ht (denominator_pos t).ne')
  simp [charge, h]

theorem continuous_line : Continuous line := by
  have hd : Continuous (fun t : ℝ => 1 + t^2) :=
    continuous_const.add (continuous_id.pow 2)
  have hn : ∀ t : ℝ, 1 + t^2 ≠ 0 := fun t => (denominator_pos t).ne'
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [line, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk] <;>
    apply Complex.continuous_ofReal.comp
  · exact continuous_const.div hd hn
  · exact continuous_id.div hd hn
  · exact continuous_id.div hd hn
  · exact (continuous_id.pow 2).div hd hn

theorem line_limit : Tendsto line (𝓝[≠] (0 : ℝ)) (𝓝[{P | Proj P}] E) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · rw [← line_zero]
    exact (continuous_line.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact Eventually.of_forall proj_line

theorem charge_limit :
    Tendsto (charge ∘ line) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (charge_line ht).symm

theorem discontinuous : ¬ ContinuousWithinAt charge {P | Proj P} E := by
  intro hc
  have h := tendsto_nhds_unique (hc.tendsto.comp line_limit) charge_limit
  rw [charge_E] at h
  exact one_ne_zero h

def sa (P : M) (hp : Proj P) : selfAdjoint M := ⟨P, hp.1.isSelfAdjoint⟩

theorem finite_relation :
    (5 : ℕ) • (sa (line 2) (proj_line 2) + sa (line (-2)) (proj_line (-2))) =
    (2 : ℕ) • sa E proj_E + (8 : ℕ) • sa F proj_F := by
  apply Subtype.ext
  change (5 : ℕ) • (line 2 + line (-2)) = (2 : ℕ) • E + (8 : ℕ) • F
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [line, E, F, Matrix.smul_apply, nsmul_eq_mul]

theorem no_additive_extension :
    ¬ ∃ f : selfAdjoint M →+ ℝ, ∀ (P : M) (hp : Proj P), f (sa P hp) = charge P := by
  rintro ⟨f, hf⟩
  have h := congrArg f finite_relation
  norm_num [map_nsmul, hf, charge_E, charge_F, charge_line, nsmul_eq_mul] at h

theorem no_linear_extension :
    ¬ ∃ f : selfAdjoint M →ₗ[ℝ] ℝ, ∀ (P : M) (hp : Proj P), f (sa P hp) = charge P := by
  rintro ⟨f, hf⟩
  exact no_additive_extension ⟨f.toAddMonoidHom, hf⟩

/-- The jump at E forces uniform error at least 1/2, even for a nonlinear
approximant continuous just at E relative to the projection set. -/
theorem continuous_error_lower_bound {g : M → ℝ} {δ : ℝ}
    (hc : ContinuousWithinAt g {P | Proj P} E)
    (herr : ∀ P, Proj P → |charge P - g P| ≤ δ) : 1 / 2 ≤ δ := by
  have hl : Tendsto (fun t => |charge (line t) - g (line t)|)
      (𝓝[≠] (0 : ℝ)) (𝓝 |0 - g E|) :=
    (charge_limit.sub (hc.tendsto.comp line_limit)).abs
  have h0 := le_of_tendsto hl (Eventually.of_forall fun t => herr _ (proj_line t))
  have h1 := herr E proj_E
  rw [charge_E] at h1
  linarith [(abs_le.mp h0).1, (abs_le.mp h1).2]

/-- The same uniform obstruction on the actual self-adjoint domain. -/
theorem dual_error_lower_bound (f : selfAdjoint M →L[ℝ] ℝ) {δ : ℝ}
    (herr : ∀ (P : M) (hp : Proj P), |charge P - f (sa P hp)| ≤ δ) :
    1 / 2 ≤ δ := by
  let path : ℝ → selfAdjoint M := fun t => sa (line t) (proj_line t)
  have hc : Continuous path := continuous_line.subtype_mk _
  have he : path 0 = sa E proj_E := Subtype.ext line_zero
  have ht := ((f.continuous.comp hc).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hl : Tendsto (fun t => |charge (line t) - f (path t)|)
      (𝓝[≠] (0 : ℝ)) (𝓝 |0 - f (path 0)|) := (charge_limit.sub ht).abs
  have h0 := le_of_tendsto hl (Eventually.of_forall fun t => herr _ (proj_line t))
  have h1 := herr E proj_E
  rw [he] at h0
  rw [charge_E] at h1
  linarith [(abs_le.mp h0).1, (abs_le.mp h1).2]

/-- The excluded factor already fails at defect zero. -/
theorem counterexample :
    ∃ μ : M → ℝ, μ 0 = 0 ∧ μ 1 = 0 ∧ μ E = 1 ∧ μ F = -1 ∧
      (∀ P, Proj P → |μ P| ≤ 1) ∧
      (∀ P Q, Proj P → Proj Q → P * Q = 0 → μ (P + Q) = μ P + μ Q) ∧
      ¬ ContinuousWithinAt μ {P | Proj P} E ∧
      ¬ ∃ f : selfAdjoint M →ₗ[ℝ] ℝ, ∀ (P : M) (hp : Proj P), f (sa P hp) = μ P :=
  ⟨charge, charge_zero, charge_one, charge_E, charge_F, fun _ => charge_bound,
    fun _ _ => exact_add, discontinuous, no_linear_extension⟩

end EMG.Exception
