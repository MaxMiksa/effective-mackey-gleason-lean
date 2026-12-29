import EffectiveMackeyGleason.SharpCapacity
import EffectiveMackeyGleason.MatrixTrials

noncomputable section
namespace EMG.MatrixTransport
open SharpCapacity Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
abbrev A (n : ℕ) := ↥(selfAdjoint (Matrix (Fin n) (Fin n) ℂ))
abbrev H (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)
abbrev D (n : ℕ) := A n →L[ℝ] ℝ
variable {n : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

local instance realSpace (n : ℕ) : NormedSpace ℝ (A n) where
  norm_smul_le r x := norm_smul_le r x.val

def flatten (n : ℕ) : A n →ₗ[ℝ] H n where
  toFun x := (EuclideanSpace.equiv _ ℂ).symm (fun ij => x.val ij.2 ij.1)
  map_add' _ _ := by apply PiLp.ext; intro; rfl
  map_smul' _ _ := by apply PiLp.ext; intro; rfl

theorem injective (n : ℕ) : Function.Injective (flatten n) := by
  intro x y e
  apply Subtype.ext
  ext i j : 2
  exact congrArg (fun z : H n => z (j,i)) e

local instance (n : ℕ) : FiniteDimensional ℝ (A n) :=
  FiniteDimensional.of_injective _ (injective n)

theorem column (a : A n) (j : Fin n) : ∑ i, ‖a.val i j‖^2 ≤ ‖a‖^2 := by
  have h := Matrix.l2_opNorm_mulVec a.val (EuclideanSpace.single j 1)
  rw [EuclideanSpace.norm_single,norm_one,mul_one] at h
  have k := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [PiLp.norm_sq_eq_of_L2] at k
  change (∑ i, ‖(a.val.mulVec (Pi.single j 1)) i‖^2) ≤ _ at k
  rw [Matrix.mulVec_single_one] at k
  exact k

def hs (n : ℕ) := (Real.sqrt n)⁻¹ • flatten n

theorem hs_le (x : A n) : ‖hs n x‖ ≤ ‖x‖ := by
  have h : ‖flatten n x‖^2 ≤ n*‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => column x j)
  have a : ‖flatten n x‖ ≤ Real.sqrt n * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt (by positivity)]
  rw [hs,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases k : n = 0
  · simp [k]
  exact (inv_mul_le_iff₀ (by positivity)).mpr a

theorem hs_inj (n : ℕ) : Function.Injective (hs n) := by
  intro x y e
  by_cases k : n = 0
  · subst n
    exact Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
  apply injective n
  exact smul_right_injective (H n) (by positivity : (Real.sqrt n)⁻¹ ≠ 0) e

def pair (n : ℕ) : A n →ₗ[ℝ] Module.Dual ℝ (A n) where
  toFun a := {
    toFun := fun x => ⟪hs n a,hs n x⟫_ℝ
    map_add' := by intros; rw [map_add,inner_add_right]
    map_smul' := by intros; rw [map_smul,real_inner_smul_right]; rfl }
  map_add' := by intros; ext; simp [inner_add_left]
  map_smul' := by intros; ext; simp only [map_smul,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,real_inner_smul_left,smul_eq_mul]; rfl

theorem perfect (n : ℕ) : Function.Bijective (pair n) := by
  have h : Function.Injective (pair n) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have k : ⟪hs n x,hs n x⟫_ℝ = 0 := LinearMap.congr_fun hx x
    apply hs_inj n
    rw [map_zero]
    exact inner_self_eq_zero.mp k
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp h⟩

def representation (n : ℕ) : A n ≃ₗ[ℝ] D n :=
  (LinearEquiv.ofBijective _ (perfect n)).trans LinearMap.toContinuousLinearMap

def density (n : ℕ) : D n →ₗ[ℝ] H n :=
  (hs n).comp (representation n).symm.toLinearMap

theorem action (φ : D n) (x : A n) : φ x = ⟪density n φ,hs n x⟫_ℝ := by
  have h := (representation n).apply_symm_apply φ
  exact (congrArg (fun ψ : D n => ψ x) h).symm

theorem dominance (φ : D n) : ‖φ‖ ≤ ‖density n φ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [Real.norm_eq_abs,action]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hs_le x) (norm_nonneg _))

/-- The matrix trace calculus is independent of any finite-family
approximation, enlargement of the ambient space, or limiting transport. -/
structure Calculus (n : ℕ) where
  S : D n → D n
  P : D n → ℝ
  square : ∀ x, ‖density n (S x)‖^2 = ‖x‖
  positive : ∀ x, 0 ≤ P x
  derivative : ∀ x h t, HasDerivAt (fun u : ℝ => P (x-u • h))
    (-(3/2) * ⟪density n (S (x-t • h)),density n h⟫_ℝ) t
  model : Nonempty (SignedRoot.Model (density n) S)

theorem transport (c : Calculus n) : Transport (A n) := by
  intro k ξ
  exact ⟨{
    Y := fun _ => D n
    B := fun _ => D n
    H := fun _ => H n
    restrict := fun _ => id
    extend := fun _ => id
    down := fun _ _ _ => le_rfl
    up := fun _ _ _ => le_rfl
    conv := fun _ => tendsto_const_nhds
    embed := fun _ => id
    iso := fun _ => isometry_id
    dense := fun _ => denseRange_id
    J := fun _ => density n
    S := fun _ => c.S
    P := fun _ => c.P
    traceData := fun _ => ⟨dominance,c.square,c.positive,c.derivative,c.model⟩ }⟩

theorem strict (g : Expanders) (c : Calculus n) :
    ∃ k : ℝ, k < 16.38710 ∧ Kzero (A n) k :=
  ⟨kappa,kappa_bounds.2,linearization g (transport c)⟩

end EMG.MatrixTransport
