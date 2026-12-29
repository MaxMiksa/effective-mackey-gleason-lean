import EffectiveMackeyGleason.BarrierMatrix

open Matrix
open scoped Matrix
noncomputable section
namespace EffectiveMackeyGleason.Barrier

variable {I : Type*} [Fintype I] [DecidableEq I] {i j : I}

def axis (i : I) := stdBasisMatrix i i (1:ℂ)

def swap (i j : I) := stdBasisMatrix i j (1:ℂ) + stdBasisMatrix j i (1:ℂ)

def plus (i j : I) := (1/2:ℝ) • (axis i + axis j + swap i j)
def minus (i j : I) := (1/2:ℝ) • (axis i + axis j - swap i j)

theorem axis_line (i : I) : Line (axis i) := by
  constructor
  · simp [Matrix.IsHermitian,axis]
  · simp [axis]
  · rw [axis,Matrix.trace,StdBasisMatrix.diag_same]
    simp

theorem plane_products (hij : i ≠ j) :
    (axis i + axis j)*(axis i + axis j) = axis i + axis j ∧
    (axis i + axis j)*swap i j = swap i j ∧
    swap i j*(axis i + axis j) = swap i j ∧
    swap i j*swap i j = axis i + axis j := by
  simp [axis,swap,Matrix.add_mul,Matrix.mul_add,hij,hij.symm,add_comm]

omit [Fintype I] in
theorem swap_hermitian (i j : I) : (swap i j).IsHermitian := by
  simp [Matrix.IsHermitian,swap,add_comm]

theorem swap_trace (hij : i ≠ j) : (swap i j).trace = 0 := by
  rw [swap,trace_add,Matrix.trace,Matrix.trace,StdBasisMatrix.diag_zero _ _ _ hij.symm,
    StdBasisMatrix.diag_zero _ _ _ hij]
  simp

theorem plus_line (hij : i ≠ j) : Line (plus i j) := by
  have hd := (axis_line i).hermitian.add (axis_line j).hermitian
  constructor
  · unfold Matrix.IsHermitian plus
    rw [conjTranspose_smul,star_trivial,(hd.add (swap_hermitian i j)).eq]
  · obtain ⟨a,b,c,d⟩ := plane_products hij
    unfold plus
    rw [smul_mul_assoc,mul_smul_comm,Matrix.add_mul,Matrix.mul_add,a,b,Matrix.mul_add,c,d]
    module
  · rw [plus,trace_smul,trace_add,swap_trace hij,add_zero,trace_add,Complex.smul_re,
      Complex.add_re,(axis_line i).trace,(axis_line j).trace,smul_eq_mul]
    norm_num

theorem minus_line (hij : i ≠ j) : Line (minus i j) := by
  have hd := (axis_line i).hermitian.add (axis_line j).hermitian
  constructor
  · unfold Matrix.IsHermitian minus
    rw [conjTranspose_smul,star_trivial,(hd.sub (swap_hermitian i j)).eq]
  · obtain ⟨a,b,c,d⟩ := plane_products hij
    unfold minus
    rw [smul_mul_assoc,mul_smul_comm,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,a,b,c,d]
    module
  · rw [minus,trace_smul,trace_sub,swap_trace hij,sub_zero,trace_add,Complex.smul_re,
      Complex.add_re,(axis_line i).trace,(axis_line j).trace,smul_eq_mul]
    norm_num

theorem orthogonal_pairs (hij : i ≠ j) :
    axis i * axis j = 0 ∧ plus i j * minus i j = 0 := by
  constructor
  · simp [axis,hij]
  obtain ⟨a,b,c,d⟩ := plane_products hij
  unfold plus minus
  rw [smul_mul_assoc,mul_smul_comm,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,a,b,c,d]
  module

omit [Fintype I] in
theorem four_distinct (hij : i ≠ j) :
    axis i ≠ axis j ∧ axis i ≠ plus i j ∧ axis i ≠ minus i j ∧
    axis j ≠ plus i j ∧ axis j ≠ minus i j ∧ plus i j ≠ minus i j := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro e
    have he := congrArg (fun M : Matrix I I ℂ => M i i) e
    simp [axis,stdBasisMatrix,hij,hij.symm] at he
  all_goals
    intro e
    have he := congrArg (fun M : Matrix I I ℂ => (M i j).re) e
    norm_num [axis,plus,minus,swap,stdBasisMatrix,hij,hij.symm,Complex.smul_re] at he

omit [Fintype I] in
theorem balanced_four (i j : I) :
    (1/4:ℝ) • axis i + (1/4:ℝ) • axis j +
      (-1/4:ℝ) • plus i j + (-1/4:ℝ) • minus i j = 0 := by
  unfold plus minus
  module

omit [Fintype I] in
theorem balanced_pair (i : I) :
    (1/2:ℝ) • axis i + (-1/2:ℝ) • axis i = 0 := by module

end EffectiveMackeyGleason.Barrier
