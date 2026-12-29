import EffectiveMackeyGleason.PlaneGlue
import EffectiveMackeyGleason.Embed
import EffectiveMackeyGleason.PolarForm
import EffectiveMackeyGleason.RankExtension

noncomputable section
namespace EMG.FinitePlane
open Operator Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {n : ℕ}
set_option maxHeartbeats 1300000


variable {f : Proj (Mat n) → ℝ} {r B ε : ℝ}

theorem rotate_ray (x : Vec n) : ray (Complex.I • x) = ray x := by
  ext i j : 2
  simp only [ray,PiLp.smul_apply,smul_eq_mul,star_mul,Complex.star_def,
    Complex.conj_I]
  calc
    _ = -(Complex.I * Complex.I) * (x i * (starRingEnd ℂ) (x j)) := by ring
    _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul]

theorem ray_fit (hn : 3 ≤ n) (hr : 0 ≤ r) (h : LocalFit f r) :
    ∃ φ : sa (Mat n) →L[ℝ] ℝ, LineFit f φ (distortion (2*n)*r) := by
  obtain ⟨g,hg,u⟩ := local_to_quadratic hn hr h
  let b := stdOrthonormalBasis ℝ (Vec n)
  let T := extend b (polar (evenPart g))
  obtain ⟨φ,hφ⟩ := represent T
  refine ⟨φ,fun x hx p hp => ?_⟩
  have estimate (y : Vec n) (hy : ‖y‖ = 1) (e : p.val.val = ray y) :
      |f p - T y y| ≤ distortion (2*n)*r := by
    have a := gluing b hr (even_fit hg) (even_neg g) y hy
    have k : p.val.val = ray (-y) := by rw [e]; ext i j : 2; simp [ray]
    have card : Fintype.card (Fin (Module.finrank ℝ (Vec n))) = 2*n := by rw [Fintype.card_fin,size]
    rw [card,Nat.cast_mul,Nat.cast_ofNat,evenPart,u y hy p e,
      u (-y) (by rw [norm_neg,hy]) p k,add_self_div_two] at a
    exact a
  have e : p.val = form x := Subtype.ext hp
  have z := estimate x hx hp
  have w := estimate (Complex.I • x) (by rw [norm_smul,Complex.norm_I,hx,one_mul])
    (hp.trans (rotate_ray x).symm)
  rw [e,hφ]
  exact abs_le.mpr ⟨by linarith [abs_le.mp z,abs_le.mp w],by linarith [abs_le.mp z,abs_le.mp w]⟩

def constant (n : ℕ) (c : ℝ) := (n:ℝ)*(distortion (2*n)*c+1)

theorem extension (hn : 3 ≤ n) (d : Datum f B ε) {c : ℝ} (hc : 0 ≤ c)
    (h : LocalFit f (c*ε)) :
    ∃ φ : sa (Mat n) →L[ℝ] ℝ, (∀ p : Proj (Mat n),
      |f p - φ p.val| ≤ constant n c * ε) ∧ ‖φ‖ ≤ 2*(B + constant n c * ε) := by
  have he := d.error
  obtain ⟨φ,a⟩ := ray_fit hn (mul_nonneg hc he) h
  have v (p : Proj (Mat n)) : |f p - φ p.val| ≤ constant n c * ε := by
    refine (rank_bound d (by unfold distortion; positivity) a p).trans_eq ?_
    unfold constant
    ring
  exact ⟨φ,v,norm_bound d v⟩

end EMG.FinitePlane
