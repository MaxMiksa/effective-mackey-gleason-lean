import EffectiveMackeyGleason.Flat
import EffectiveMackeyGleason.Balanced
import EffectiveMackeyGleason.Compression

noncomputable section
namespace EMG.FiniteCut
open Flat Balanced Matrix Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] {s : Finset J} {a r : J → ℝ}

def mass (p : Mat I) (c : I → Bool) := cross (fun i j => ‖p i j‖^2) c

theorem aggregate (p : J → Mat I) (ha : ∀ k ∈ s, 0 ≤ a k) (n : 2 ≤ Fintype.card I) :
    ∃ c : I → Bool, size c = Fintype.card I / 2 ∧
    (∑ k ∈ s, a k * off (p k)) ≤ 6 * ∑ k ∈ s, a k * mass (p k) c := by
  let w := fun i j => ∑ k ∈ s, a k * ‖p k i j‖^2
  obtain ⟨c,hc,h⟩ := choose_cut n w (fun i j => sum_nonneg fun k hk =>
    mul_nonneg (ha k hk) (sq_nonneg _))
  have x : (∑ k ∈ s, a k * off (p k)) =
      ∑ i, ∑ j, if i = j then 0 else w i j := by
    simp only [off,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h,w]
  have y : (∑ k ∈ s, a k * mass (p k) c) = cross w c := by
    simp only [mass,cross,w,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_left_comm _ _ _
  exact ⟨c,hc,by rw [x,y]; exact h⟩

theorem same_basis (p : J → Mat I) (ha : ∀ k ∈ s, 0 ≤ a k) (n : 2 ≤ Fintype.card I)
    (tr : ∀ k ∈ s, trace (p k) = (Fintype.card I:ℂ)*r k)
    (sa : ∀ k ∈ s, (p k)ᴴ = p k) (pr : ∀ k ∈ s, p k * p k = p k) :
    ∃ U : Mat I, U * Uᴴ = 1 ∧
      (Fintype.card I:ℝ) * (∑ k ∈ s, a k * (r k*(1-r k))) ≤
        2 * ∑ k ∈ s, a k * off (rotate U (p k)) := by
  obtain ⟨V,hV⟩ := exists_flat I (by omega)
  have h := sum_le_sum (s:=s) fun k hk => mul_le_mul_of_nonneg_left
    (capture hV (tr k hk) (sa k hk) (pr k hk)) (ha k hk)
  simp only [mul_add,sum_add_distrib] at h
  have left : (∑ k ∈ s, a k * ((Fintype.card I:ℝ)*(r k*(1-r k)))) =
      (Fintype.card I:ℝ) * (∑ k ∈ s, a k*(r k*(1-r k))) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [left] at h
  rcases le_total (∑ k ∈ s, a k * off (p k)) (∑ k ∈ s, a k * off (rotate V (p k))) with h'|h'
  · exact ⟨V,hV.1,by linarith⟩
  · refine ⟨1,by simp,?_⟩
    simp only [rotate,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
    linarith

theorem select (p : J → Mat I) (ha : ∀ k ∈ s, 0 ≤ a k) (n : 2 ≤ Fintype.card I)
    (tr : ∀ k ∈ s, trace (p k) = (Fintype.card I:ℂ)*r k)
    (sa : ∀ k ∈ s, (p k)ᴴ = p k) (pr : ∀ k ∈ s, p k * p k = p k) :
    ∃ (U : Mat I) (c : I → Bool), U * Uᴴ = 1 ∧ size c = Fintype.card I / 2 ∧
      (∑ k ∈ s, a k * (r k*(1-r k))) ≤
        12 * ∑ k ∈ s, a k * (mass (rotate U (p k)) c / Fintype.card I) := by
  obtain ⟨U,hU,h⟩ := same_basis p ha n tr sa pr
  obtain ⟨c,hc,l⟩ := aggregate (fun k => rotate U (p k)) ha n
  refine ⟨U,c,hU,hc,?_⟩
  have hp : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card I ≠ 0)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hp))
  rw [mul_assoc 12, sum_mul (s:=s) (f:=fun k => a k * (mass (rotate U (p k)) c / Fintype.card I))]
  have e (x : ℝ) (y : ℝ) : x * (y / Fintype.card I) * Fintype.card I = x*y := by
    rw [mul_assoc,div_mul_cancel₀ _ hp]
  simp only [e]
  linarith

end EMG.FiniteCut
