import EffectiveMackeyGleason.RealizeCorners

noncomputable section
namespace EMG.Realize
open Matrix
open scoped Matrix.L2OpNorm

variable {n : ℕ}

/-- Spectral multipliers preserve commutation, including on repeated eigenspaces. -/
theorem calc_commutes (u : unitary (Space n)) (f : Fin n → ℝ)
    (g : ℝ → ℝ) (a : Space n) (h : a * calcReal u f = calcReal u f * a) :
    a * calcReal u (g ∘ f) = calcReal u (g ∘ f) * a := by
  have hunit : u.val * star u.val = 1 := u.property.2
  let b := star u.val * a * u.val
  have hb : conjugate u b = a := by
    change u.val * (star u.val * a * u.val) * star u.val = a
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hunit, one_mul, Matrix.mul_assoc, hunit, mul_one]
  have hi : Function.Injective (conjugate u) := by
    have left : Function.LeftInverse (fun x : Space n => star u.val * x * u.val) (conjugate u) := by
      intro x
      change star u.val * (u.val * x * star u.val) * u.val = x
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        unitary.coe_star_mul_self, one_mul, Matrix.mul_assoc, unitary.coe_star_mul_self, mul_one]
    exact left.injective
  have hd (F : Fin n → ℝ) :
      calcReal u F = conjugate u (diagonal (fun i => (F i : ℂ))) := rfl
  rw [← hb, hd, ← map_mul, ← map_mul] at h ⊢
  apply congrArg (conjugate u)
  have he := hi h
  ext i j : 2
  have hij := congrArg (fun M : Space n => M i j) he
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply] at hij ⊢
  by_cases hz : b i j = 0
  · simp [hz]
  rw [mul_comm _ (b i j)] at hij
  have hf : f j = f i := Complex.ofReal_injective (mul_left_cancel₀ hz hij)
  rw [hf, mul_comm]

/-- A multiplier vanishing at zero cannot enlarge the supporting corner. -/
theorem calc_supported (u : unitary (Space n)) (f : Fin n → ℝ)
    (g : ℝ → ℝ) (hg : g 0 = 0) (a : Space n) (h : a * calcReal u f = calcReal u f) :
    a * calcReal u (g ∘ f) = calcReal u (g ∘ f) := by
  let d : Fin n → ℝ := fun i => g (f i) / f i
  have he : g ∘ f = f * d := by
    funext i
    simp only [Function.comp_apply, Pi.mul_apply, d]
    by_cases hi : f i = 0
    · simp [hi, hg]
    exact (mul_div_cancel₀ _ hi).symm
  rw [he, ← calc_mul, ← Matrix.mul_assoc, h]

end EMG.Realize
