import EffectiveMackeyGleason.RealSubspace
import EffectiveMackeyGleason.DualCalculus
import EffectiveMackeyGleason.DartRamanujan

noncomputable section
namespace EMG.MatrixTransport
open SharpCapacity
open scoped Matrix.L2OpNorm
attribute [local instance] realSpace

/-- No family of graphs or trace calculus is an input. -/
theorem complex_uniform (n : ℕ) [NeZero n] : Kzero (A n) kappa :=
  linearization_of_transport (DualSpectral.full_transport n)

/-- The real part is a norm-one retraction in the operator norm. -/
theorem real_uniform (n : ℕ) [NeZero n] : Kzero (RealRetraction.R n) kappa :=
  RealRetraction.real_retract (complex_uniform n)

/-- A single strict numerical bound works in all positive dimensions. -/
theorem uniform_constant :
    ∃ k : ℝ, k < 16.38710 ∧ ∀ n : ℕ, 0 < n →
      Kzero (A n) k ∧ Kzero (RealRetraction.R n) k := by
  refine ⟨kappa,kappa_bounds.2,?_⟩
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  exact ⟨complex_uniform n,real_uniform n⟩

end EMG.MatrixTransport
