import EffectiveMackeyGleason.MatrixTrace
import Mathlib.Tactic

noncomputable section
namespace EMG.Reflected
open Matrix Finset Compression
open scoped Matrix ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev M (I : Type*) := Matrix I I ℂ

def upper (t x : ℝ) : ℝ := if t ≤ x then 1 else 0
def strict (t x : ℝ) : ℝ := if t < x then 1 else 0
def defectAt (t x : ℝ) := upper t x + strict (1-t) x - 2*x

theorem anti (t x : ℝ) : defectAt t x + defectAt t (1-x) = 0 := by
  unfold defectAt upper strict
  split_ifs <;> linarith

/-- A symmetric matrix of masses supported on complementary eigenvalues
pairs the interior spectrum. The endpoints contribute no defect. -/
theorem reflect {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (d : I → ℝ) (w : I → I → ℝ)
    (sym : ∀ i j, w i j = w j i)
    (row : ∀ i, ∑ j, w i j = 4*d i*(1-d i))
    (edge : ∀ i j, w i j = 0 ∨ d j = 1-d i) :
    ∑ i, upper t (d i) + ∑ i, strict (1-t) (d i) = 2*∑ i, d i := by
  let z (i : I) := defectAt t (d i) / (4*d i*(1-d i))
  have pair (i j : I) : w i j*z i + w j i*z j = 0 := by
    rw [sym j i,← mul_add]
    rcases edge i j with h|h
    · rw [h,zero_mul]
    unfold z
    rw [h,sub_sub_cancel,show 4*(1-d i)*d i = 4*d i*(1-d i) by ring,
      ← add_div,anti,zero_div,mul_zero]
  have s : ∑ i, ∑ j, w i j * z i = 0 := by
    have a : (∑ i, ∑ j, w i j * z i) + ∑ i, ∑ j, w j i * z j = 0 := by
      simp only [← sum_add_distrib,pair,sum_const_zero]
    conv at a =>
      lhs
      rhs
      rw [sum_comm]
    linarith
  have k (i : I) : ∑ j, w i j*z i = defectAt t (d i) := by
    rw [← sum_mul,row]
    unfold z
    by_cases h : 4*d i*(1-d i) = 0
    · rw [h,zero_mul]
      unfold defectAt strict upper
      rcases (mul_eq_zero.mp h) with g|g
      · have h0 : d i = 0 := by linarith
        rw [h0]
        split_ifs <;> linarith [ht.1,ht.2]
      · have h1 : d i = 1 := by linarith
        rw [h1]
        split_ifs <;> linarith [ht.1,ht.2]
    exact mul_div_cancel₀ _ h
  simp only [k,defectAt,sum_sub_distrib,sum_add_distrib,← mul_sum] at s
  exact sub_eq_zero.mp s

def rotate (u : Matrix.unitaryGroup I ℂ) (x : M I) := star u.val * x * u.val

theorem rotation_mul (u : Matrix.unitaryGroup I ℂ) (x y : M I) :
    rotate u (x*y) = rotate u x * rotate u y := by
  unfold rotate
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (star u.val * x) u.val (star u.val),
    ← unitary.coe_star,unitary.coe_mul_star_self,Matrix.mul_one]

theorem rotation_self (u : Matrix.unitaryGroup I ℂ) {x : M I} (h : x.IsHermitian) :
    (rotate u x).IsHermitian := by
  unfold rotate IsHermitian
  simp only [conjTranspose_mul,star_eq_conjTranspose,conjTranspose_conjTranspose,h.eq,
    Matrix.mul_assoc]

theorem weights {D B : M I} (h : D.IsHermitian) (g : B.IsHermitian)
    (sq : B*B = D+D+(D+D)-(D+D)*(D+D)) (comm : B*D+D*B=B) :
    ∃ w : I → I → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
      (∀ i, ∑ j, w i j = 4*h.eigenvalues i*(1-h.eigenvalues i)) ∧
      ∀ i j, w i j = 0 ∨ h.eigenvalues j = 1-h.eigenvalues i := by
  let u := h.eigenvectorUnitary
  let W := rotate u B
  have hw := rotation_self u g
  have a : rotate u D = diagonal (fun i => (h.eigenvalues i : ℂ)) :=
    h.star_mul_self_mul_eq_diagonal
  have add (x y) : rotate u (x+y) = rotate u x + rotate u y := by
    simp [rotate,mul_add,add_mul]
  have sub (x y) : rotate u (x-y) = rotate u x - rotate u y := by
    simp [rotate,mul_sub,sub_mul]
  refine ⟨fun i j => ‖W i j‖^2,fun _ _ => sq_nonneg _,?_,?_,?_⟩
  · intro i j
    change ‖rotate u B i j‖^2 = _
    rw [← hw.apply i j, Complex.star_def,Complex.norm_conj]
  · intro i
    change (∑ j, ‖rotate u B i j‖^2) = _
    rw [← hermitian_square_diag hw,← rotation_mul,sq,sub,rotation_mul,add,add,a]
    simp [sub_apply,add_apply,Matrix.mul_apply,diagonal_apply,ite_mul,mul_ite]
    ring
  · intro i j
    have e := congrArg (fun x => rotate u x i j) comm
    simp only [add,rotation_mul,a,add_apply,mul_diagonal,diagonal_mul] at e
    have k : W i j * ((h.eigenvalues j : ℂ) + h.eigenvalues i - 1) = 0 := by
      unfold W
      linear_combination e
    rcases mul_eq_zero.mp k with z|z
    · left; simp [z]
    right
    have b := congrArg Complex.re z
    simp at b
    linarith

omit [DecidableEq I] in
theorem pair_identities {p q D : M I} (hp : p*p=p) (hq : q*q=q)
    (e : D+D=p+q) : (p-q)*(p-q) = D+D+(D+D)-(D+D)*(D+D) ∧
    (p-q)*D+D*(p-q)=p-q := by
  constructor
  · rw [e]
    noncomm_ring [hp,hq]
  have k : (p-q)*(D+D)+(D+D)*(p-q) = (p-q)+(p-q) := by
    rw [e]
    noncomm_ring [hp,hq]
  have eq : (p-q)*D+D*(p-q)+((p-q)*D+D*(p-q)) = (p-q)+(p-q) := by
    rw [← k]
    noncomm_ring
  exact (smul_right_injective (M I) (by norm_num : (2:ℂ) ≠ 0)) (by simpa only [two_smul] using eq)

end EMG.Reflected
