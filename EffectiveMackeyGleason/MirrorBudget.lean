import EffectiveMackeyGleason.MirrorLink
import EffectiveMackeyGleason.SharpBounds

noncomputable section
namespace EMG.Sync
open Finset Set EffectiveMackeyGleason.Mirror
universe u

/-- Fiberwise data for one member of a finite test list. No common
choice of a deterministic reflection is part of the input. -/
def Moments {J : Type} [Fintype J] (m : ℕ) (w : J → ℝ)
    (weight old : ℝ) (next : J → ℝ) : Prop :=
  (weight = 0 ∧ old = 0 ∧ ∀ j, next j = 0) ∨
  ∃ (Y Z : Type u) (_ : AddCommGroup Z) (_ : Module ℝ Z)
      (ev : Y → Z →ₗ[ℝ] ℝ) (fee : Z →ₗ[ℝ] ℝ)
      (unit z : Z) (zs : J → Z) (r : Y → ℝ)
      (q : Y → J → ℝ) (A L : Y → J → ℝ → ℝ),
    (∀ a, (∀ y, 0 ≤ ev y a) → 0 ≤ fee a) ∧
    fee unit = weight ∧ fee z = old ∧ (∀ j, fee (zs j) = next j) ∧
    (∀ y, ev y unit = 1) ∧ (∀ y, ev y z = h (r y)) ∧
    (∀ y j, ev y (zs j) = sample m (A y j)) ∧
    (∀ y, r y ∈ Icc (0:ℝ) 1) ∧
    (∀ y j, Tails (r y) (A y j) (L y j)) ∧
    (∀ y j, moment (r y) (A y j) = (r y*(1-r y)-q y j)/2) ∧
    ∀ y, ∑ j, w j*q y j ≤ r y*(1-r y)/62 + 1/(4*(m:ℝ)^3)

theorem expected {J : Type} [Fintype J] {m : ℕ} {w : J → ℝ}
    {weight old : ℝ} {next : J → ℝ}
    (hm : 0 < m) (pos : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1)
    (data : Moments.{u} m w weight old next) :
    ∑ j, w j * next j ≤ ratio*old + 2*weight*(1/m) := by
  rcases data with ⟨rfl,rfl,n⟩ | ⟨Y,Z,a,b,ev,fee,unit,z,zs,r,q,A,L,
    mono,hu,hz,hn,eu,ez,en,hr,tails,mom,hq⟩
  · simp [n]
  have cap := mono (ratio • z + (2/(m:ℝ)) • unit - ∑ j, w j • zs j) (by
    intro y
    simp only [map_sub,map_add,map_sum,map_smul,smul_eq_mul,ez,eu,en,mul_one,sub_nonneg]
    exact sampled_contraction_verified (hr y) hm w (q y) pos total (A y) (L y)
      (tails y) (mom y) (hq y))
  simp only [map_sub,map_add,map_sum,map_smul,smul_eq_mul,hu,hz,hn,sub_nonneg] at cap
  simpa only [div_eq_mul_inv,one_mul,mul_right_comm (2:ℝ) _ weight] using cap

theorem terminal_variance {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    2*r*(1-r) ≤ h r ∧ h r ≤ 1/2 :=
  Penalty.potential hr.1 hr.2 (power_cube
    (mul_nonneg (mul_nonneg (by norm_num) hr.1) (sub_nonneg.mpr hr.2)))

end EMG.Sync
