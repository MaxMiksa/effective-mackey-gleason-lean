import EffectiveMackeyGleason.RayFieldFinite

noncomputable section
namespace EMG.RayField
open Operator
open scoped Matrix.L2OpNorm

variable {M I : Type*} [CStarAlgebra M] [Fintype I] {f : Proj M → ℝ} {B ε : ℝ}

theorem component (j : I → NonUnitalStarAlgHom ℂ Plane M)
    (o : ∀ i k, i ≠ k → j i 1 * j k 1 = 0) (x : I → Plane) (i : I) :
    j i 1 * (∑ k, j k (x k)) = j i (x i) ∧
    (∑ k, j k (x k)) * j i 1 = j i (x i) := by
  classical
  rw [Finset.mul_sum,Finset.sum_mul]
  constructor
  · rw [Finset.sum_eq_single i]
    · rw [← map_mul,one_mul]
    · intro k _ h
      calc
        _ = (j i 1*j k 1)*j k (x k) := by rw [mul_assoc,← map_mul,one_mul]
        _ = 0 := by rw [o i k h.symm,zero_mul]
    · simp
  · rw [Finset.sum_eq_single i]
    · rw [← map_mul,mul_one]
    · intro k _ h
      calc
        _ = j k (x k)*(j k 1*j i 1) := by rw [← mul_assoc,← map_mul,mul_one]
        _ = 0 := by rw [o k i h,mul_zero]
    · simp

theorem product_cover (w : Model M) (j : I → NonUnitalStarAlgHom ℂ Plane M)
    (hj : ∀ i, Function.Injective (j i)) (o : ∀ i k, i ≠ k → j i 1 * j k 1 = 0)
    (span : Function.Surjective (fun x : I → Plane => ∑ i, j i (x i)))
    (p : sa M) (hp : w.spectral.proj p) :
    ∃ x : I → Face, p = ∑ i, (push (j i) (x i)).val := by
  obtain ⟨x,h⟩ := span p.val
  change (∑ i, j i (x i)) = p.val at h
  have fac (i) : IsSelfAdjoint (x i) ∧ x i*x i = x i := by
    obtain ⟨a,b⟩ := component j o x i
    rw [h] at a b
    have u := (w.proj _).mp hp
    constructor
    · change star (x i) = x i
      apply hj i
      rw [map_star,← a,star_mul,u.1,← map_star,star_one,b,a]
    · apply hj i
      rw [map_mul,← a,mul_assoc,← mul_assoc p.val, b,← a,mul_assoc,u.2,← mul_assoc,← map_mul,one_mul]
  refine ⟨fun i => ⟨x i,fac i⟩,?_⟩
  apply Subtype.ext
  exact h.symm.trans (map_sum (sa M).subtype
    (fun i => (push (j i) ⟨x i,fac i⟩).val) Finset.univ).symm

/-- On a finite product the same continuous functional serves every projection.
No choice of a frame, calibrated basis or test relation is assumed. -/
theorem product_fit (w : Model M) (d : Datum f B ε) (hm : LocalBorel (readout f))
    (j : I → NonUnitalStarAlgHom ℂ Plane M) (hj : ∀ i, Function.Injective (j i))
    (o : ∀ i k, i ≠ k → j i 1 * j k 1 = 0)
    (span : Function.Surjective (fun x : I → Plane => ∑ i, j i (x i))) :
    ∃ φ, TightField.FieldFit w.spectral w.spectral.proj (readout f) φ
      (219/8*Fintype.card I) (219/8*Fintype.card I) ε :=
  field_fit w d hm j hj o (product_cover w j hj o span)

theorem borel_field (w : Model M) (d : Datum f B ε) (hm : LocalBorel (readout f))
    (j : I → NonUnitalStarAlgHom ℂ Plane M) (hj : ∀ i, Function.Injective (j i))
    (o : ∀ i k, i ≠ k → j i 1 * j k 1 = 0)
    (span : Function.Surjective (fun x : I → Plane => ∑ i, j i (x i)))
    (size : Fintype.card I ≤ 9) (corner : sa M → Prop)
    (sub : ∀ p, corner p → w.spectral.proj p) :
    ∃ φ, TightField.FieldFit w.spectral corner (readout f) φ
      TightField.Branch.borel.complexPair TightField.Branch.borel.complexFull ε := by
  obtain ⟨φ,_,fit⟩ := product_fit w d hm j hj o span
  have n : (Fintype.card I : ℝ) ≤ 9 := by exact_mod_cast size
  refine ⟨φ,fun p hp => (fit p (sub p hp)).trans ?_,fun p hp => (fit p hp).trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ d.error
    change 219/8*(Fintype.card I : ℝ) ≤ 263
    linarith
  · apply mul_le_mul_of_nonneg_right _ d.error
    change 219/8*(Fintype.card I : ℝ) ≤ 2983
    linarith

end EMG.RayField
