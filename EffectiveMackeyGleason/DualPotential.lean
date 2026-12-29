import EffectiveMackeyGleason.DualSpectral
import EffectiveMackeyGleason.DifferentialPotential

noncomputable section
namespace EMG.DualSpectral
open MatrixTransport Differential Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
attribute [local instance] MatrixTransport.realSpace
variable {n : ℕ}
set_option maxHeartbeats 1400000

theorem density_tau (x y : D n) :
    ⟪density n x,density n y⟫_ℝ = tau ((rep x).val * (rep y).val) := by
  change ⟪hs n (rep x),hs n (rep y)⟫_ℝ = _
  rw [trace_pair,tau,div_eq_inv_mul]

def potential (x : D n) : ℝ := tau (fc (herm (rep x)) (fun r => |r| * Real.sqrt |r|))

theorem positive (x : D n) : 0 ≤ potential x := by
  rw [potential,← tau_rot (herm (rep x)).eigenvectorUnitary,fc_basic]
  unfold tau
  apply div_nonneg _ (by positivity)
  simp only [Differential.diag,trace_diagonal,Complex.re_sum,Complex.ofReal_re,
    Function.comp_apply]
  exact sum_nonneg (fun _ _ => by positivity)

theorem derivative (x h : D n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => potential (x-u • h))
      (-(3/2) * ⟪density n (lift SignedRoot.scalar (x-t • h)),density n h⟫_ℝ) t := by
  let a := fun s : ℝ => (rep (x-s • h)).val
  have e : a = fun s : ℝ => (rep x).val - s • (rep h).val := by
    funext s
    unfold a rep
    rw [map_sub,map_smul]
    rfl
  have ha (s : ℝ) := herm (rep (x-s • h))
  have ca : Continuous a := by rw [e]; fun_prop
  have hd : ∀ s, a s - a t = (s-t) • (-(rep h).val) := by
    intro s
    rw [e]
    simp only [sub_smul,smul_neg]
    abel
  have eq := potential_derivative a ha ca (-(rep h).val) t hd
  rw [density_tau,rep_lift]
  rw [Matrix.mul_neg,show ∀ b : M n, tau (-b) = -tau b from fun b => by simp [tau, neg_div],
    mul_neg,← neg_mul] at eq
  exact eq

end EMG.DualSpectral
