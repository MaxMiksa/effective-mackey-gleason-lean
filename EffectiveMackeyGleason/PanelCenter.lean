import EffectiveMackeyGleason.TrialCenter
import EffectiveMackeyGleason.JointInterpolation

noncomputable section
namespace EMG.Panel
open Pricing OddFit Finset Sync
open EffectiveMackeyGleason.Joint
universe u
variable {I : Type u} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {m j : ℕ} {p : I → X} {f : I → ℝ} {ε L z d b : ℝ}
set_option maxHeartbeats 1000000

def table : ℕ → ℕ
  | 0 => grid7
  | 1 => grid6
  | 2 => grid5
  | 3 => grid4
  | 4 => grid3
  | 5 => grid2
  | 6 => grid1
  | _ => grid0

def stage (j : ℕ) (x : ℝ) :=
  (EffectiveMackeyGleason.Joint.potential (table j) x + 1/512^2)/2

theorem front {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : stage 0 x ≤ R7/2 :=
  div_le_div_of_nonneg_right (final_allowance hx.1 hx.2) (by norm_num)

theorem back {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 2*(x*(1-x)) ≤ stage 7 x := by
  change _ ≤ (EffectiveMackeyGleason.Joint.potential grid0 x + 1/512^2)/2
  linarith only [initial_allowance hx.1 hx.2]

/-- The positive fee is applied only to finite sums, after testing the order at each
character. The final correction for interpolation is carried through all stages. -/
structure Center (I : Type u) where
  Y : Type u
  Z : Type u
  [ringZ : NormedCommRing Z]
  [algZ : NormedAlgebra ℝ Z]
  ev : Y → Z →ₐ[ℝ] ℝ
  fee : Z →L[ℝ] ℝ
  pos : ∀ z, (∀ y, 0 ≤ ev y z) → 0 ≤ fee z
  r : I → Z
  hr : ∀ i y, ev y (r i) ∈ Set.Icc (0:ℝ) 1
  H : ℕ → I → Z
  evalH : ∀ j i y, ev y (H j i) = stage j (ev y (r i))

attribute [instance] Center.ringZ Center.algZ
variable (C : Center I)

def height (j : ℕ) (i : I) := C.fee (C.H j i)

theorem mass_pos : 0 ≤ C.fee 1 := C.pos 1 (fun _ => by simp)

theorem unit_pos : 0 ≤ R7*C.fee 1 :=
  mul_nonneg (by rw [R7_exact]; norm_num) (mass_pos C)

theorem start (i : I) : height C 0 i ≤ R7*C.fee 1/2 := by
  have h := C.pos ((R7/2) • (1:C.Z) - C.H 0 i) (by
    intro y
    simpa only [map_sub,map_smul,map_one,smul_eq_mul,mul_one,C.evalH,sub_nonneg]
      using front (C.hr i y))
  rw [map_sub,map_smul,smul_eq_mul] at h
  unfold height
  linarith

theorem finish (i : I) : 2*C.fee (C.r i*(1-C.r i)) ≤ height C 7 i := by
  have h := C.pos (C.H 7 i - (2:ℝ) • (C.r i*(1-C.r i))) (by
    intro y
    simpa only [map_sub,map_smul,map_one,map_mul,smul_eq_mul,C.evalH,sub_nonneg]
      using back (C.hr i y))
  rwa [map_sub,map_smul,smul_eq_mul,sub_nonneg] at h

variable {J : Type*} [Fintype J] {w : J → ℝ}

theorem expected (i : I) (v : J → Fin m → I) (c : ℝ)
    (law : ∀ y, ∑ a, w a * mean (fun k => stage (j+1) (C.ev y (C.r (v a k)))) ≤
      stage j (C.ev y (C.r i)) + 2*c*R7*(1/m)) :
    ∑ a, w a * mean (height C (j+1) ∘ v a) ≤
      1*height C j i + 2*(c*(R7*C.fee 1))*(1/m) := by
  let z : C.Z := C.H j i + (2*c*R7*(1/m)) • (1:C.Z) -
    ∑ a, w a • ((m:ℝ)⁻¹ • ∑ k, C.H (j+1) (v a k))
  have hz : 0 ≤ C.fee z := by
    apply C.pos
    intro y
    simpa only [z,mean,map_sub,map_add,map_smul,map_one,map_sum,smul_eq_mul,C.evalH,
      mul_one,sub_nonneg] using law y
  simp only [z,map_sub,map_add,map_smul,map_sum,smul_eq_mul,sub_nonneg] at hz
  simp only [height,mean,Function.comp_apply,smul_eq_mul,one_mul]
  convert hz using 1
  ring

end EMG.Panel
