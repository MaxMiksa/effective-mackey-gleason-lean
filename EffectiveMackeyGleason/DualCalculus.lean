import EffectiveMackeyGleason.DualPotential
import EffectiveMackeyGleason.DifferentialTransport

noncomputable section
namespace EMG.DualSpectral
open MatrixTransport Differential SignedRoot
open scoped Matrix.L2OpNorm InnerProductSpace
attribute [local instance] MatrixTransport.realSpace
variable {n : ℕ}
set_option maxHeartbeats 1600000

def part : D n → D n := lift Differential.pos

abbrev matrix (d : D n) := herm (rep d)

theorem part_pos (d : D n) : (rep (part d)).val = fc (matrix d) Differential.pos := by
  rw [part,rep_lift]; rfl

theorem part_neg (d : D n) : (rep (part (-d))).val = fc (matrix d) Differential.neg := by
  have e : part d - part (-d) = d := split d
  have r : (rep (part d)).val - (rep (part (-d))).val = (rep d).val := by
    change (rep (part d) - rep (part (-d)) : A n).val = _
    rw [rep,rep,← map_sub,e]
    rfl
  rw [part_pos] at r
  exact sub_right_inj.mp (r.trans (fc_split (matrix d)).symm)

theorem pair_eq (x y : D n) :
    pairing (density n) x y = tau ((rep x).val * (rep y).val) := density_tau x y

def positiveKernel (d z : D n) :
    Kernel (pairing (density n) (part d) (part z))
      (pairing (density n) (part d) (part (-z))) :=
  Differential.reindex (plusKernel (matrix d) (matrix z))
    (by rw [pair_eq,part_pos,part_pos]) (by rw [pair_eq,part_pos,part_neg])

def negativeKernel (d z : D n) :
    Kernel (pairing (density n) (part (-d)) (part z))
      (pairing (density n) (part (-d)) (part (-z))) :=
  Differential.reindex (minusKernel (matrix d) (matrix z))
    (by rw [pair_eq,part_neg,part_pos]) (by rw [pair_eq,part_neg,part_neg])

theorem rep_sum (x : D n) :
    (rep (part x + part (-x))).val =
      fc (matrix x) Differential.pos + fc (matrix x) Differential.neg := by
  rw [← part_pos,← part_neg]
  unfold rep
  rw [map_add]
  rfl

theorem tested (d z : D n) :
    test d (lift (fun r => r * |r|) z) =
      tau (fc (matrix d) sgn * fc (matrix z) (fun r => r * |r|)) := by
  let w := lift (fun r => r * |r|) z
  change w (transform (rep d) polarity) = _
  rw [action, real_inner_comm]
  change ⟪hs n (transform (rep d) polarity), hs n (rep (lift _ z))⟫_ℝ = _
  rw [rep_lift,trace_pair,tau,div_eq_inv_mul]
  rfl

theorem test_derivative (v d : D n) (t : ℝ) :
    let z := v + t • d
    HasDerivAt (fun u : ℝ => test d (lift (fun r => r * |r|) (v + u • d)))
      (2 * pairing (density n) (part d + part (-d)) (part z + part (-z)) -
        4 * ((positiveKernel d z).integral - (negativeKernel d z).integral)) t := by
  let a := fun s : ℝ => (rep (v + s • d)).val
  have e : a = fun s : ℝ => (rep v).val + s • (rep d).val := by
    funext s
    unfold a rep
    rw [map_add,map_smul]
    rfl
  have ca : Continuous a := by rw [e]; fun_prop
  have hd : ∀ s, a s - a t = (s-t) • (rep d).val := by
    intro s
    rw [e]
    simp only [sub_smul]
    abel
  dsimp only
  simp only [tested,positiveKernel,negativeKernel,reindex_value,pair_eq,rep_sum]
  exact signed_derivative a (fun s => matrix (v+s • d)) ca _ (matrix d) t hd

def model (n : ℕ) [NeZero n] : Model (density n) (lift scalar) where
  part := part
  split := split
  square := lift (fun r => r * |r|)
  inverse := inverse
  test := test
  contractive := contractive
  plus := positiveKernel
  minus := negativeKernel
  derivative := test_derivative

def calculus (n : ℕ) [NeZero n] : MatrixTransport.Calculus n where
  S := lift scalar
  P := potential
  square := mass
  positive := positive
  derivative := derivative
  model := ⟨model n⟩

theorem full_transport (n : ℕ) [NeZero n] : SharpCapacity.Transport (A n) :=
  MatrixTransport.transport (calculus n)

end EMG.DualSpectral
