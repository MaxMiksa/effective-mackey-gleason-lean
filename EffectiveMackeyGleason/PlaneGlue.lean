import EffectiveMackeyGleason.PlanePolar
import EffectiveMackeyGleason.PlaneBasis

noncomputable section
namespace EMG.FinitePlane
open Operator Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {n : ℕ}
set_option maxHeartbeats 1300000

variable {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ (Vec n)) {r : ℝ}

theorem expand_step {F : Vec n → Vec n → ℝ} (a : Step F r)
    (z : ∀ y, F 0 y = 0) (x y : Vec n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |F x y - ∑ i, b.repr x i * F (b i) y| ≤ (Fintype.card I:ℝ)*(3*r) := by
  classical
  have h (s : Finset I) :
      |F (∑ i ∈ s, b.repr x i • b i) y - ∑ i ∈ s, b.repr x i * F (b i) y| ≤
        (s.card:ℝ)*(3*r) := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      have k := truncation b x hx (insert i s)
      rw [sum_insert hi,add_comm] at k
      have v := a _ (b i) y (b.repr x i) (truncation b x hx s) (b.norm_eq_one i).le
        hy.le k (coefficient_bound b x hx i)
      rw [sum_insert hi,add_comm (b.repr x i • b i),sum_insert hi,card_insert_of_not_mem hi,
        Nat.cast_add,Nat.cast_one]
      exact abs_le.mpr ⟨by linarith [abs_le.mp v,abs_le.mp ih],
        by linarith [abs_le.mp v,abs_le.mp ih]⟩
  simpa only [b.sum_repr,card_univ] using h univ

def distortion (m : ℝ) := 2 + (1+Real.sqrt m)*m*3

def evenPart (g : Vec n → ℝ) (x : Vec n) := (g x + g (-x))/2

theorem even_neg (g : Vec n → ℝ) (x : Vec n) : evenPart g (-x) = evenPart g x := by
  simp only [evenPart,neg_neg]; ring

theorem even_fit {g : Vec n → ℝ} (a : QuadraticFit g r) : QuadraticFit (evenPart g) r := by
  intro x y z
  obtain ⟨φ,h⟩ := a x y z
  refine ⟨φ,fun v hv => ?_⟩
  have e : form (-v) = form v := by
    apply Subtype.ext
    ext i j : 2
    simp [form,ray]
  have h₂ := h (-v) (Submodule.neg_mem _ hv)
  rw [e,norm_neg] at h₂
  unfold evenPart
  exact abs_le.mpr ⟨by linarith [abs_le.mp (h v hv),abs_le.mp h₂],
    by linarith [abs_le.mp (h v hv),abs_le.mp h₂]⟩

theorem gluing {g : Vec n → ℝ} (hr : 0 ≤ r) (a : QuadraticFit g r)
    (ev : ∀ x, g (-x) = g x) (x : Vec n) (hx : ‖x‖ = 1) :
    |g x - extend b (polar g) x x| ≤ distortion (Fintype.card I) * r := by
  obtain ⟨h₁,h₂⟩ := local_step hr a
  let t := (Fintype.card I : ℝ)*(3*r)
  have l := expand_step b h₁ (fun y => by simp [polar,ev]) x x hx hx
  have u (i : I) :
      |polar g (b i) x - ∑ j, b.repr x j * polar g (b i) (b j)| ≤ t :=
    expand_step b h₂ (fun y => by simp [polar]) x (b i) hx (b.norm_eq_one i)
  let f (i : I) := polar g (b i) x - ∑ j, b.repr x j * polar g (b i) (b j)
  have m : |∑ i, b.repr x i * f i| ≤ Real.sqrt (Fintype.card I) * t := by
    calc
      _ ≤ ∑ i, |b.repr x i| * t := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (u i) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (coefficient_mass b x hx) (by unfold t; positivity)
  simp only [f,mul_sub,sum_sub_distrib] at m
  have d := diagonal_error hr a x hx
  change |g x - ∑ i, b.repr x i * ∑ j, b.repr x j * polar g (b i) (b j)| ≤ _
  unfold distortion
  unfold t at m
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp l).1,(abs_le.mp m).1,(abs_le.mp d).1],
    by linarith only [(abs_le.mp l).2,(abs_le.mp m).2,(abs_le.mp d).2]⟩

end EMG.FinitePlane
