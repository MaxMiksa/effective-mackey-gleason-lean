import EffectiveMackeyGleason.PanelCenter
import EffectiveMackeyGleason.JointTails

noncomputable section
namespace EMG.Panel
open EffectiveMackeyGleason.Joint
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε b c d : ℝ}

open Pricing OddFit Finset Sync

variable {J : Type*} [Fintype J] {w : J → ℝ} {r : ℝ} {m j : ℕ} {x : J → Fin m → ℝ}

def Experiment (w : J → ℝ) (x : J → Fin m → ℝ) (r c : ℝ) : Prop :=
  ∃ (A B : J → ℝ → ℝ) (δ : ℝ), (∀ a, EffectiveMackeyGleason.Mirror.Tails r (A a) (B a)) ∧
    (∀ a k, x a k = A a (((k.val:ℝ)+1)/m)) ∧ 0 ≤ δ ∧
    8*δ + 1024/m ≤ 4*c*R7*(1/m) ∧
    (20/41)*r*(1-r) - δ ≤ ∑ a, w a * EffectiveMackeyGleason.Mirror.moment r (A a)

theorem step_table (hj : j < 7) :
    table j = EffectiveMackeyGleason.Joint.grid (6-j+1) ∧ table (j+1) = EffectiveMackeyGleason.Joint.grid (6-j) := by
  interval_cases j <;> constructor <;> rfl

theorem mean_stage (hm : 0 < m) (y : Fin m → ℝ) (A : ℝ → ℝ)
    (hy : ∀ k, y k = A (((k.val:ℝ)+1)/m)) :
    mean (fun k => stage j (y k)) = (sample (table j) m A + 1/512^2)/2 := by
  have hn : (m:ℝ) ≠ 0 := by positivity
  unfold mean stage sample
  simp only [hy,smul_eq_mul,← sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  field_simp
  ring_nf
  simp

theorem decay (hj : j < 7) (hm : 0 < m) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (e : Experiment w x r c) :
    ∑ a, w a * mean (fun k => stage (j+1) (x a k)) ≤
      stage j r + 2*c*R7*(1/m) := by
  obtain ⟨A,B,δ,tails,hx,hd,cap,law⟩ := e
  have h := sampled_contraction (6-j) (by omega) hr hm w hw hs A B tails hd law
  have q (a : J) := mean_stage (j := j+1) hm (x a) (A a) (hx a)
  simp only [q,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,← sum_mul,hs,one_mul]
  unfold stage
  rw [(step_table hj).1,(step_table hj).2]
  rw [mul_div_assoc]
  linarith only [h,cap]

end EMG.Panel
