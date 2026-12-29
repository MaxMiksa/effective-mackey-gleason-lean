import EffectiveMackeyGleason.RayFieldCorner
import EffectiveMackeyGleason.TightFieldFit

noncomputable section
namespace EMG.RayField
open Operator
open scoped Matrix.L2OpNorm

variable {M I : Type*} [CStarAlgebra M] {f : Proj M → ℝ} {B ε : ℝ}

def cut (a : sa M) : sa M →L[ℝ] sa M :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨a.val*x.val*a.val,by
        change star (a.val*x.val*a.val) = _
        rw [star_mul,star_mul,a.property,x.property,mul_assoc]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change a.val*(x.val+y.val)*a.val = a.val*x.val*a.val + a.val*y.val*a.val
        rw [mul_add,add_mul]
      map_smul' := by
        intro r x
        apply Subtype.ext
        change a.val*(r • x.val)*a.val = r • (a.val*x.val*a.val)
        rw [mul_smul_comm,smul_mul_assoc] }
    (‖a.val‖*‖a.val‖) (fun x => by
      change ‖a.val*x.val*a.val‖ ≤ ‖a.val‖*‖a.val‖*‖x.val‖
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _)).trans (by ring_nf; exact le_rfl)))

theorem sum_error (w : Model M) (d : Datum f B ε) (p : I → Proj M)
    (o : ∀ i k, i ≠ k → (p i).val.val*(p k).val.val = 0)
    (φ : sa M →L[ℝ] ℝ)
    (b : ∀ i, |f (p i) - φ (p i).val| ≤ (211/8)*ε) (s : Finset I) :
    w.spectral.proj (∑ i ∈ s, (p i).val) ∧
      |readout f (∑ i ∈ s, (p i).val) - φ (∑ i ∈ s, (p i).val)| ≤ (219/8)*s.card*ε := by
  classical
  have D := datum w d
  induction s using Finset.induction_on with
  | empty => simp [w.spectral.zero,D.zero]
  | @insert i s hi ih =>
    let y := ∑ k ∈ s, (p k).val
    have h : w.spectral.proj (p i).val := (w.proj _).mpr (p i).property
    have g : w.spectral.orth (p i).val y := by
      apply (w.orth _ _).mpr
      have eq : y.val = ∑ k ∈ s, (p k).val.val := by
        exact map_sum (sa M).subtype (fun k => (p k).val) s
      rw [eq,Finset.mul_sum]
      exact Finset.sum_eq_zero fun k hk => o i k (by rintro rfl; contradiction)
    have t := D.add _ _ h ih.1 g
    rw [defect,readout_proj] at t
    rw [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi]
    refine ⟨w.spectral.sum_proj h ih.1 g,?_⟩
    rw [map_add]
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp t,abs_le.mp ih.2,abs_le.mp (b i)]

variable [Fintype I]

/-- A finite clopen partition with a matrix copy on each cell. -/
theorem finite_fit (w : Model M) (d : Datum f B ε) (hm : LocalBorel (readout f))
    (j : I → NonUnitalStarAlgHom ℂ Plane M) (hj : ∀ i, Function.Injective (j i))
    (o : ∀ i k, i ≠ k → j i 1 * j k 1 = 0) :
    ∃ φ : sa M →L[ℝ] ℝ, ∀ p : I → Face,
      let y := ∑ i, (push (j i) (p i)).val
      |readout f y - φ y| ≤ (219/8)*Fintype.card I*ε := by
  classical
  choose L _ hL using fun i => corner_fit (j i) (hj i) d hm
  let C := fun i => cut (push (j i) whole).val
  let φ := ∑ i, (L i).comp (C i)
  refine ⟨φ,fun p => ?_⟩
  let a := fun i => push (j i) (p i)
  have sep (i k) (h : i ≠ k) (x z : Plane) : j i x * j k z = 0 := by
    calc
      _ = j i x * (j i 1 * j k 1) * j k z := by
        rw [← mul_assoc,← map_mul,mul_one,mul_assoc,← map_mul,one_mul]
      _ = 0 := by rw [o i k h,mul_zero,zero_mul]
  have own (i) : C i (a i).val = (a i).val := by
    apply Subtype.ext
    change j i 1 * j i (p i).val * j i 1 = j i (p i).val
    rw [← map_mul,one_mul,← map_mul,mul_one]
  have b (i) : φ (a i).val = L i (a i).val := by
    unfold φ
    rw [ContinuousLinearMap.sum_apply,Finset.sum_eq_single i]
    · rw [ContinuousLinearMap.comp_apply,own]
    · intro k _ hki
      have z : C k (a i).val = 0 := by
        apply Subtype.ext
        change j k 1 * j i (p i).val * j k 1 = 0
        rw [sep k i hki,zero_mul]
      rw [ContinuousLinearMap.comp_apply,z,map_zero]
    · simp
  exact (sum_error w d a (fun i k h => sep i k h _ _) φ
    (fun i => by rw [b]; exact hL i (p i)) Finset.univ).2

theorem field_fit (w : Model M) (d : Datum f B ε) (hm : LocalBorel (readout f))
    (j : I → NonUnitalStarAlgHom ℂ Plane M) (hj : ∀ i, Function.Injective (j i))
    (o : ∀ i k, i ≠ k → j i 1 * j k 1 = 0)
    (cover : ∀ x, w.spectral.proj x → ∃ p : I → Face, x = ∑ i, (push (j i) (p i)).val) :
    ∃ φ, TightField.FieldFit w.spectral w.spectral.proj (readout f) φ
      (219/8*Fintype.card I) (219/8*Fintype.card I) ε := by
  obtain ⟨φ,b⟩ := finite_fit w d hm j hj o
  have h : Fits w.spectral (readout f) φ (219/8*Fintype.card I*ε) := by
    intro x hx
    obtain ⟨p,rfl⟩ := cover x hx
    exact b p
  exact ⟨φ,h,h⟩

end EMG.RayField
