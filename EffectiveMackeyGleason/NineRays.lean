import EffectiveMackeyGleason.ComplexCharts

noncomputable section
namespace EMG.NineRays
open ComplexCharts Complex
open scoped Matrix.L2OpNorm ComplexConjugate InnerProductSpace

def raw : Fin 9 → Fin 3 → ℂ :=
  ![![1,0,0], ![0,1,0], ![0,0,1],
    ![1,1,0], ![1,I,0], ![1,0,1], ![1,0,I], ![0,1,1], ![0,1,I]]

def scale : Fin 9 → ℝ := ![1,1,1,1/2,1/2,1/2,1/2,1/2,1/2]

def vec (i : Fin 9) : Space := (WithLp.equiv 2 (Fin 3 → ℂ)).symm (raw i)

def ref (i : Fin 9) : Hermitian :=
  scale i • (⟨outer (vec i),outer_self _⟩ : Hermitian)

def isRay (p : Hermitian) : Prop := p.val * p.val = p.val ∧ p.val.trace = 1

theorem ref_val (i : Fin 9) : (ref i).val = scale i • outer (vec i) := rfl

theorem ref_entry (i : Fin 9) (j k : Fin 3) :
    (ref i).val j k = (scale i : ℂ) * (raw i j * conj (raw i k)) := by
  rw [ref_val,Matrix.smul_apply,Complex.real_smul]
  rfl

theorem ref_trace (i : Fin 9) : (ref i).val.trace = 1 := by
  simp only [Matrix.trace,Matrix.diag_apply,ref_entry,Fin.sum_univ_succ]
  fin_cases i <;> simp [scale,raw,Matrix.cons_val_two,Complex.conj_I,Complex.I_mul_I] <;> norm_num

theorem outer_mul (x : Space) : outer x * outer x = (outer x).trace • outer x := by
  apply Matrix.toEuclideanLin.injective
  ext v : 1
  rw [action_mul,outer_action,map_smul,outer_action,outer_trace,inner_smul_right,
    LinearMap.smul_apply,outer_action,mul_smul,smul_comm]

theorem ref_mem (i : Fin 9) : isRay (ref i) := by
  refine ⟨?_,ref_trace i⟩
  have h := ref_trace i
  rw [ref_val,Matrix.trace_smul,Complex.real_smul] at h
  rw [ref_val,Matrix.smul_mul,Matrix.mul_smul,outer_mul]
  congr 1
  rw [← Complex.coe_smul,smul_smul,h,one_smul]

def entry (j k : Fin 3) : Hermitian →ₗ[ℝ] ℂ where
  toFun p := p.val j k
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def trace : Hermitian →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (∑ i, entry i i)

theorem trace_apply (p : Hermitian) : trace p = p.val.trace.re := by
  change ((∑ i, entry i i) p).re = _
  rw [LinearMap.sum_apply]
  rfl

def coeff (a b c : ℝ) (u v w : ℂ) : Fin 9 → ℝ :=
  ![a - u.re + u.im - v.re + v.im,
    b - u.re + u.im - w.re + w.im,
    c - v.re + v.im - w.re + w.im,
    2*u.re,-2*u.im,2*v.re,-2*v.im,2*w.re,-2*w.im]

def weights (x : Space) : Fin 9 → ℝ :=
  coeff (‖x 0‖^2) (‖x 1‖^2) (‖x 2‖^2)
    (x 0 * conj (x 1)) (x 0 * conj (x 2)) (x 1 * conj (x 2))

theorem entry_sum (w : Fin 9 → ℝ) (j k : Fin 3) :
    (∑ i, w i • ref i : Hermitian).val j k =
      ∑ i, (w i : ℂ) * ((scale i : ℂ) * (raw i j * conj (raw i k))) := by
  change entry j k (∑ i, w i • ref i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Complex.real_smul]
  exact congrArg ((w i : ℂ) * ·) (ref_entry i j k)

set_option maxHeartbeats 1500000 in
theorem expansion (x : Space) :
    outer x = (∑ i, weights x i • ref i : Hermitian).val := by
  apply Matrix.ext
  intro j k
  rw [entry_sum]
  simp only [weights,coeff,scale,raw,Fin.sum_univ_succ,Finset.sum_empty,
    Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_fin_one,add_zero]
  fin_cases j <;> fin_cases k <;>
    apply Complex.ext <;>
    simp [outer,Matrix.vecMulVec_apply,Matrix.cons_val_two,Complex.sq_norm,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem parts (z : ℂ) : |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have h : (|z.re| + |z.im|)^2 ≤ (Real.sqrt 2 * ‖z‖)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg (|z.re| - |z.im|),sq_abs z.re,sq_abs z.im]
  exact le_of_sq_le_sq h (by positivity)

theorem diagonal {a : ℝ} (ha : 0 ≤ a) (u v : ℂ) :
    |a - u.re + u.im - v.re + v.im| ≤ a + |u.re| + |u.im| + |v.re| + |v.im| := by
  have h := abs_le.mp (le_refl |u.re|)
  have i := abs_le.mp (le_refl |u.im|)
  have j := abs_le.mp (le_refl |v.re|)
  have k := abs_le.mp (le_refl |v.im|)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem coeff_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (u v w : ℂ) :
    ∑ i, |coeff a b c u v w i| ≤
      a + b + c + 4*Real.sqrt 2*(‖u‖+‖v‖+‖w‖) := by
  simp only [coeff,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Matrix.cons_val_succ,Matrix.cons_val_zero,
    Matrix.cons_val_fin_one,add_zero,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [diagonal ha u v,diagonal hb u w,diagonal hc v w,parts u,parts v,parts w]

theorem unit_coords (x : Space) (hx : ‖x‖ = 1) :
    ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 = 1 := by
  have h := (outer_trace x).trans (unit_inner hx)
  simp [Matrix.trace,outer,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_add,← add_assoc] at h
  exact_mod_cast h

theorem weights_bound (x : Space) (hx : ‖x‖ = 1) :
    ∑ i, |weights x i| ≤ 1 + 4*Real.sqrt 2*(‖x 0‖*‖x 1‖ + ‖x 0‖*‖x 2‖ + ‖x 1‖*‖x 2‖) := by
  have h := coeff_bound (sq_nonneg ‖x 0‖) (sq_nonneg ‖x 1‖) (sq_nonneg ‖x 2‖)
    (x 0 * conj (x 1)) (x 0 * conj (x 2)) (x 1 * conj (x 2))
  simpa only [weights,unit_coords x hx,norm_mul,Complex.norm_conj] using h

def model : Fields.Model Hermitian where
  ray := isRay
  frame := fun p q r => isRay p ∧ isRay q ∧ isRay r ∧ p+q+r = (⟨1,by change star (1 : Mat) = 1; simp⟩ : Hermitian)
  unit := ⟨1,by change star (1 : Mat) = 1; simp⟩
  tr := trace
  trace_one := by
    intro p hp
    rw [trace_apply,hp.2,Complex.one_re]
  basis := fun _ _ _ h => h
  refRay := ref
  ref_mem := ref_mem
  expand := by
    intro p hp
    obtain ⟨x,hx,he⟩ := (matrix_ray p.val).mp ⟨p.property,hp⟩
    exact ⟨weights x,‖x 0‖,‖x 1‖,‖x 2‖,Subtype.ext (he.trans (expansion x)),
      unit_coords x hx,weights_bound x hx⟩

def matrixModel : MatrixModel model :=
  standard model rfl (fun _ => Iff.rfl) (fun _ _ _ hp hq hr h => ⟨hp,hq,hr,h⟩)

end EMG.NineRays
