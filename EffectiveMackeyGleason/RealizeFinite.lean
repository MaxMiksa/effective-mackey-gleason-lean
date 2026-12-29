import EffectiveMackeyGleason.ExchangeMatrix

noncomputable section
namespace EMG.Realize
open Cascade (Route E divisor)
open scoped Matrix.L2OpNorm

variable {n : ℕ} {ε B z : ℝ} {b : Route} {μ : Space n → ℝ}

theorem flip_mul (e : Point n) (x y : Space n) :
    flipAt e x * flipAt e y = flipAt e (x*y) := by
  let s := 1-(e.val+e.val)
  have h : s*s = 1 := by unfold s; noncomm_ring [e.property.2]
  change s*x*s*(s*y*s) = s*(x*y)*s
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (s*x) s s,h,mul_one]

theorem flip_inside {e p q : Point n} (h : flipAt e q.val = p.val)
    (x : Space n) (hx : Inside q x) : Inside p (flipAt e x) := by
  refine ⟨?_,by rw [flip_mul,hx.2.1],by rw [← h,flip_mul,hx.2.2]⟩
  let s := 1-(e.val+e.val)
  change (s*x*s).IsHermitian
  simp [Matrix.IsHermitian,s,e.property.1.eq,hx.1.eq,Matrix.mul_assoc]

theorem exchange_of_cuts (sw : Swaps n) (cuts : Cuts b μ ε) : Exchange μ ε (E b) := by
  intro p q k h
  obtain ⟨e,he⟩ := sw p q k h
  let C := cuts e (other e) (full n) (split_other e)
  refine ⟨flipAt e,C.L,flip_inside he,?_⟩
  intro x hx
  have t : Inside (full n) x := ⟨hx.1,hx.2.1,one_mul _⟩
  rw [← C.action x t]
  exact C.odd x t

local instance : CStarAlgebra (Space n) where

variable {M : Operator.Model (Space n)} {g : Operator.sa (Space n) → ℝ}

theorem matrix_add (data : Data M.spectral g B ε) :
    Additive (g ∘ hermitianPart n) ε := by
  intro p q e
  let R := matrixCoordinates M
  have h : M.spectral.orth (R.back p.val) (R.back q.val) := by
    apply (M.orth _ _).mpr
    change (hermitianPart n p.val).val * (hermitianPart n q.val).val = 0
    rw [hermitian_fixed p.property.1,hermitian_fixed q.property.1,e]
  simp only [Function.comp_apply,map_add]
  exact data.add _ _ (R.inverse p).property (R.inverse q).property h

theorem matrix_realization (data : Data M.spectral g B ε) (hn : divisor b + 1 ≤ n)
    (cuts : Cuts b (g ∘ hermitianPart n) ε)
    (even : EvenApprox (g ∘ hermitianPart n) ε z) (hz : 0 ≤ z) :
    Cascade.Realization b M.spectral g ε :=
  realization (matrixCoordinates M) data hn (matrix_add data) cuts
    (exchange_of_cuts (matrix_swaps n) cuts) even hz

theorem matrix_estimate (data : Data M.spectral g B ε) (hn : divisor b + 1 ≤ n)
    (cuts : Cuts b (g ∘ hermitianPart n) ε)
    (even : EvenApprox (g ∘ hermitianPart n) ε z) (hz : 0 ≤ z) :
    ∃ φ : Operator.sa (Space n) →L[ℝ] ℝ, Fits M.spectral g φ (Cascade.cost b * ε) :=
  Cascade.eliminate b data (matrix_realization data hn cuts even hz)

end EMG.Realize
