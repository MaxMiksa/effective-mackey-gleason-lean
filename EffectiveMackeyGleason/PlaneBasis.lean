import EffectiveMackeyGleason.FinitePlane

noncomputable section
namespace EMG.FinitePlane
open Operator Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {n : ℕ}
set_option maxHeartbeats 1300000

variable {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ (Vec n))

theorem coefficient_bound (x : Vec n) (hx : ‖x‖ = 1) (i : I) : |b.repr x i| ≤ 1 := by
  rw [b.repr_apply_apply]
  simpa [b.norm_eq_one,hx] using abs_real_inner_le_norm (b i) x

theorem truncation (x : Vec n) (hx : ‖x‖ = 1) (s : Finset I) :
    ‖∑ i ∈ s, (b.repr x i) • b i‖ ≤ 1 := by
  classical
  let v : EuclideanSpace ℝ I :=
    (EuclideanSpace.equiv I ℝ).symm (fun i => if i ∈ s then b.repr x i else 0)
  have e : b.repr.symm v = ∑ i ∈ s, (b.repr x i) • b i := by
    rw [← b.sum_repr_symm]
    change (∑ i, (if i ∈ s then b.repr x i else 0) • b i) = _
    simp [ite_smul,← sum_filter]
  rw [← e,b.repr.symm.norm_map]
  have a : ‖b.repr x‖ = 1 := by rw [b.repr.norm_map,hx]
  rw [← a]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply sum_le_sum
  intro i _
  change ‖if i ∈ s then b.repr x i else (0:ℝ)‖^2 ≤ _
  split
  · exact le_rfl
  · simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _

theorem coefficient_mass (x : Vec n) (hx : ‖x‖ = 1) :
    ∑ i, |b.repr x i| ≤ Real.sqrt (Fintype.card I) := by
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |b.repr x i|)
  have c : (∑ i, |b.repr x i|^2) = 1 := by
    simp only [← Real.norm_eq_abs,← PiLp.norm_sq_eq_of_L2,b.repr.norm_map,hx,one_pow]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  rw [c] at a
  simpa using a

def extend (F : Vec n → Vec n → ℝ) : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := fun y => ∑ i, b.repr x i * ∑ j, b.repr y j * F (b i) (b j)
    map_add' := by
      intro y z
      simp [add_mul,sum_add_distrib,mul_add]
    map_smul' := by
      intro r y
      simp only [map_smul,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      simp only [mul_assoc,mul_left_comm] }
  map_add' := by
    intro x z
    ext y
    simp [add_mul,sum_add_distrib]
  map_smul' := by
    intro r x
    ext y
    simp [mul_sum,mul_assoc]

theorem size : Module.finrank ℝ (Vec n) = 2*n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Vec n),finrank_euclideanSpace,Fintype.card_fin,Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]
  simp [Module.finrank_prod]


end EMG.FinitePlane
