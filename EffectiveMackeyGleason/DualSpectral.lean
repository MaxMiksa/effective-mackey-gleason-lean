import EffectiveMackeyGleason.MatrixTransport
import EffectiveMackeyGleason.DifferentialSpectral

noncomputable section
namespace EMG.DualSpectral
open MatrixTransport Differential Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace

variable {n : ℕ}
set_option maxHeartbeats 1200000
attribute [local instance] MatrixTransport.realSpace

def rep (φ : D n) : A n := (representation n).symm φ

theorem herm (x : A n) : x.val.IsHermitian := x.property

theorem diag_star (x : Fin n → ℝ) : star (Differential.diag x) = Differential.diag x := by
  ext i j : 2
  by_cases e : i = j
  · subst j; simp [Differential.diag,Matrix.star_apply]
  simp [Differential.diag,Matrix.star_apply,e,Ne.symm e]

def transform (x : A n) (f : ℝ → ℝ) : A n :=
  ⟨fc (herm x) f,by
    change star (back _ _) = back _ _
    rw [back,Matrix.star_mul,Matrix.star_mul,star_star,diag_star,Matrix.mul_assoc]⟩

def lift (f : ℝ → ℝ) (φ : D n) : D n := representation n (transform (rep φ) f)

theorem rep_lift (f : ℝ → ℝ) (φ : D n) :
    rep (lift f φ) = transform (rep φ) f := (representation n).symm_apply_apply _

theorem rotate (x : A n) (u : U n) {a : Fin n → ℝ} (h : rot u x.val = Differential.diag a)
    (f : ℝ → ℝ) : rot u (transform x f).val = Differential.diag (f ∘ a) :=
  fc_rot (herm x) u h f

theorem trace_pair (x y : A n) :
    ⟪hs n x, hs n y⟫_ℝ = (n : ℝ)⁻¹ * (trace (x.val * y.val)).re := by
  rw [hs,LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,
    real_inner_smul_right,← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by positivity)]
  congr 1
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  change (∑ i, ∑ j, (y.val j i * star (x.val j i)).re) = _
  have h : star x.val = x.val := x.property
  simp only [← Matrix.star_apply,h,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  simp only [mul_comm]

theorem rotated_pair (x y : A n) (u : U n) {a : Fin n → ℝ}
    (h : rot u x.val = Differential.diag a) :
    ⟪hs n x, hs n y⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, a i * entries (rot u y.val) i := by
  have t : trace (x.val * y.val) = trace (rot u x.val * rot u y.val) := by
    rw [← rot_mul,rot,trace_mul_cycle,uu,Matrix.one_mul]
  rw [trace_pair,t,h]
  simp [Differential.diag,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,
    Complex.re_sum,entries]

theorem entry_bound [NeZero n] (x : A n) (u : U n) (i : Fin n) :
    |entries (rot u x.val) i| ≤ ‖x‖ := by
  let y : A n := ⟨rot u x.val,by
    change star (star u.val * x.val * u.val) = star u.val * x.val * u.val
    rw [Matrix.star_mul,Matrix.star_mul,star_star,show star x.val = x.val from x.property,Matrix.mul_assoc]⟩
  refine (Complex.abs_re_le_norm _).trans (le_trans (b := ‖y‖) ?_ ?_)
  · exact le_of_sq_le_sq ((single_le_sum (f:=fun j => ‖y.val j i‖^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans (column y i)) (norm_nonneg _)
  change ‖star u.val * x.val * u.val‖ ≤ ‖x.val‖
  calc
    _ ≤ ‖star u.val * x.val‖ * ‖u.val‖ := norm_mul_le _ _
    _ ≤ ‖star u.val‖ * ‖x.val‖ * ‖u.val‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by rw [norm_star,CStarRing.norm_coe_unitary,one_mul,mul_one]

def polarity (x : ℝ) := if 0 ≤ x then (1 : ℝ) else -1

theorem polar_abs (x : ℝ) : x * polarity x = |x| := by
  unfold polarity
  split
  · rename_i h; rw [mul_one,abs_of_nonneg h]
  · rename_i h; rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]

theorem sign_unitary (x : A n) : (transform x polarity).val ∈ unitary (M n) := by
  let y := transform x polarity
  have h : y.val * y.val = 1 := by
    apply rot_inj (herm x).eigenvectorUnitary
    rw [rot_mul,rot_one,rotate x _ (spectral (herm x)) polarity]
    unfold Differential.diag
    rw [diagonal_mul_diagonal,← diagonal_one]
    apply congrArg (diagonal (n := Fin n) (α := ℂ))
    funext i
    simp only [Function.comp_apply,polarity,Pi.one_apply]
    split <;> simp
  have e : star y.val = y.val := y.property
  exact ⟨by rw [e,h], by rw [e,h]⟩

def test (d : D n) : D n →ₗ[ℝ] ℝ where
  toFun φ := φ (transform (rep d) polarity)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contractive [NeZero n] (d φ : D n) : test d φ ≤ ‖φ‖ := by
  let y := transform (rep d) polarity
  have e : ‖y‖ = 1 := CStarRing.norm_of_mem_unitary (sign_unitary _)
  exact (le_abs_self (φ y)).trans (by simpa [e] using φ.le_opNorm y)

theorem dual_norm [NeZero n] (φ : D n) (u : U n) {a : Fin n → ℝ}
    (h : rot u (rep φ).val = Differential.diag a) :
    ‖φ‖ = (n : ℝ)⁻¹ * ∑ i, |a i| := by
  have eq (y : A n) : φ y = (n : ℝ)⁻¹ * ∑ i, a i * entries (rot u y.val) i :=
    (action φ y).trans (rotated_pair (rep φ) y u h)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro y
    rw [Real.norm_eq_abs,eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
      mul_assoc,Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (entry_bound y u i) (abs_nonneg _)
  · apply le_trans (b := test φ φ) _ (contractive φ φ)
    change _ ≤ φ (transform (rep φ) polarity)
    rw [eq,rotate (rep φ) u h polarity]
    simp [entries,Differential.diag,polar_abs]

theorem mass [NeZero n] (φ : D n) :
    ‖density n (lift SignedRoot.scalar φ)‖ ^ 2 = ‖φ‖ := by
  let x := rep φ
  let u := (herm x).eigenvectorUnitary
  have h := spectral (herm x)
  change ‖hs n (rep (lift SignedRoot.scalar φ))‖ ^ 2 = _
  rw [rep_lift,← real_inner_self_eq_norm_sq,dual_norm φ u h,
    rotated_pair _ _ u (rotate _ u h SignedRoot.scalar),rotate _ u h SignedRoot.scalar]
  simp [entries,Differential.diag,← sq,SignedRoot.scalar_mass]

theorem inverse (φ : D n) : lift (fun t => t * |t|) (lift SignedRoot.scalar φ) = φ := by
  apply (representation n).symm.injective
  change rep _ = rep φ
  rw [rep_lift,rep_lift]
  apply Subtype.ext
  let u := (herm (rep φ)).eigenvectorUnitary
  have h := spectral (herm (rep φ))
  apply rot_inj u
  rw [rotate _ u (rotate _ u h SignedRoot.scalar),h]
  simp [Function.comp_def,SignedRoot.scalar_inverse]

theorem split (φ : D n) :
    lift (fun t => max t 0) φ - lift (fun t => max t 0) (-φ) = φ := by
  apply (representation n).symm.injective
  rw [map_sub]
  change rep _ - rep _ = rep φ
  rw [rep_lift,rep_lift,show rep (-φ) = -rep φ from map_neg _ _]
  apply Subtype.ext
  let x := rep φ
  let u := (herm x).eigenvectorUnitary
  have h := spectral (herm x)
  have e : rot u (-x : A n).val = Differential.diag (fun i => -(herm x).eigenvalues i) := by
    change star u.val * (-x.val) * u.val = _
    rw [Matrix.mul_neg,Matrix.neg_mul]
    change -(rot u x.val) = _
    rw [h]
    simp [Differential.diag,← diagonal_neg]
  apply rot_inj u
  rw [show ∀ a b : A n, (a-b : A n).val = a.val - b.val from fun _ _ => rfl,rot_sub,rotate _ u h,rotate _ u e,h]
  ext i j : 2
  by_cases he : i = j
  · subst j
    simp only [Matrix.sub_apply,Differential.diag,diagonal_apply_eq,Function.comp_apply,
      ← Complex.ofReal_sub]
    congr 1
    simp only [max_def]; split_ifs <;> linarith
  simp [Differential.diag,he]

end EMG.DualSpectral
