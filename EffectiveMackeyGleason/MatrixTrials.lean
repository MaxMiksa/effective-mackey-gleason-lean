import EffectiveMackeyGleason.ReflectionSpectrum
import EffectiveMackeyGleason.MatrixMatching
import EffectiveMackeyGleason.Mirror

noncomputable section
namespace EMG.Reflected
open Matrix Finset Compression EffectiveMackeyGleason.Mirror
open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

def count (g : ℝ → ℝ → ℝ) (d : I → ℝ) (t : ℝ) :=
  (∑ i, g t (d i)) / Fintype.card I

theorem tails_of_weights (d : I → ℝ) (w : I → I → ℝ)
    (sym : ∀ i j, w i j = w j i)
    (row : ∀ i, ∑ j, w i j = 4*d i*(1-d i))
    (edge : ∀ i j, w i j = 0 ∨ d j = 1-d i) :
    Tails ((∑ i, d i)/Fintype.card I) (count upper d) (count strict d) := by
  have bound (t : ℝ) : count upper d t ∈ Set.Icc (0:ℝ) 1 := by
    unfold count
    constructor
    · apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg fun i _ => by unfold upper; split <;> norm_num
    · have h : ∑ i, upper t (d i) ≤ ∑ _ : I, (1:ℝ) := by
        apply sum_le_sum; intros; unfold upper; split <;> norm_num
      simpa using (div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))).trans
        (by simpa using (div_self_le_one (Fintype.card I : ℝ)))
  refine ⟨fun t _ => bound t,?_,?_,?_,?_⟩
  · intro t _
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => by
      unfold strict upper; split_ifs <;> linarith) (Nat.cast_nonneg _)
  · intro t _ s _ e
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => by
      unfold strict upper; split_ifs <;> linarith) (Nat.cast_nonneg _)
  · intro t ht
    unfold count
    rw [← add_div,reflect ht d w sym row edge,mul_div_assoc]
  · intro t _ s _ e
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => by
      unfold upper; split_ifs <;> linarith) (Nat.cast_nonneg _)

theorem distribution {p q D : M I} (hp : p*p=p) (hq : q*q=q)
    (gp : p.IsHermitian) (gq : q.IsHermitian) (h : D.IsHermitian) (e : D+D=p+q) :
    Tails (matrixMean D) (count upper h.eigenvalues) (count strict h.eigenvalues) ∧
    (∫ t in (0:ℝ)..1, count upper h.eigenvalues t * (2*t)) = matrixMean (D*D) := by
  obtain ⟨b,c⟩ := pair_identities hp hq e
  obtain ⟨w,pos,sym,row,edge⟩ := weights h (gp.sub gq) b c
  have hd (i : I) : h.eigenvalues i ∈ Set.Icc (0:ℝ) 1 := by
    have k := sum_nonneg (s:=univ) (fun j _ => pos i j)
    rw [row i] at k
    constructor <;> nlinarith [sq_nonneg (h.eigenvalues i),sq_nonneg (1-h.eigenvalues i)]
  constructor
  · unfold matrixMean
    rw [spectral_trace h]
    exact tails_of_weights _ w sym row edge
  simp only [matrixMean,spectral_square h,count,div_mul_eq_mul_div,sum_mul]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finset_sum]
  · congr 1
    apply sum_congr rfl
    intro i _
    simp_rw [mul_comm (upper _ _) _,upper]
    rw [threshold_integral (fun t => 2*t) (hd i).1 (hd i).2,intervalIntegral.integral_const_mul]
    simp only [id_eq,integral_id]
    ring
  · exact fun i _ => (threshold_integrable _).mul_continuousOn
      (show Continuous (fun t : ℝ => 2*t) by fun_prop).continuousOn

def traceMean : M I →+ ℝ where
  toFun := matrixMean
  map_zero' := by simp [matrixMean]
  map_add' _ _ := by simp [matrixMean,add_div]

omit [DecidableEq I] in
theorem cyclic (a b : M I) : traceMean (a*b) = traceMean (b*a) := by
  change matrixMean _ = matrixMean _
  rw [matrixMean,matrixMean,trace_mul_comm]

variable [Nonempty I]

theorem trace_law {p s D : M I} (hp : p*p=p) (gp : p.IsHermitian)
    (hs : s*s=1) (gs : s.IsHermitian) (hd : D+D=p+s*p*s) (h : D.IsHermitian) :
    Tails (matrixMean p) (count upper h.eigenvalues) (count strict h.eigenvalues) ∧
    moment (matrixMean p) (count upper h.eigenvalues) =
      (matrixMean p*(1-matrixMean p) -
        matrixMean ((p-matrixMean p • (1:M I))*s*(p-matrixMean p • (1:M I))*s))/2 := by
  have q : (s*p*s)*(s*p*s)=s*p*s := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (s*p) s s,hs,mul_one,Matrix.mul_assoc s p p,hp]
  have gq : (s*p*s).IsHermitian := by
    simp [Matrix.IsHermitian,gp.eq,gs.eq,Matrix.mul_assoc]
  obtain ⟨t,k⟩ := distribution hp q gp gq h hd
  have eq : matrixMean D = matrixMean p := by
    have a := congrArg traceMean hd
    rw [map_add,map_add,cyclic (s*p),← Matrix.mul_assoc,hs,one_mul] at a
    change traceMean D = traceMean p
    linarith
  rw [eq] at t
  refine ⟨t,operator_moment traceMean cyclic t hp hs hd ?_ ?_ ?_ rfl k⟩
  · simp [mul_smul_comm,smul_mul_assoc]
  · change matrixMean _ = _
    simp [matrixMean,mul_smul_comm,trace_smul,pow_two,div_eq_mul_inv,mul_assoc]
  · change matrixMean _ = _
    have hn : (Fintype.card I:ℝ) ≠ 0 := by positivity
    simp [matrixMean,mul_smul_comm,smul_mul_assoc,trace_smul,pow_two,hn]
    field_simp

end EMG.Reflected
