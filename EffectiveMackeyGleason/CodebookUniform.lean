import EffectiveMackeyGleason.MatrixMatching
import EffectiveMackeyGleason.CodebookBounds

noncomputable section
namespace EMG.Codebook
open Finset Equiv
open EffectiveMackeyGleason.Matching (weight total_weight weight_pos)
variable {n : ℕ}

variable {α β : Type} [Fintype α] [Fintype β]

def avg (f : α → ℝ) := ∑ i, weight α * f i

theorem avg_const [Nonempty α] (r : ℝ) : avg (fun _ : α => r) = r := by
  rw [avg,← sum_mul,total_weight,one_mul]

theorem avg_sum (f : α → β → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_le [Nonempty α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (weight_pos _).le

theorem avg_sub (f g : α → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem invariant (f : Perm (Fin n) → ℝ) (τ : Perm (Fin n)) :
    avg (fun σ => f (σ * τ)) = avg f :=
  Equiv.sum_comp (Equiv.mulRight τ) (fun σ => weight (Perm (Fin n)) * f σ)

theorem uniform_one (f : Fin n → ℝ) (i : Fin n) :
    (n:ℝ) * avg (fun σ : Perm (Fin n) => f (σ i)) = ∑ j, f j := by
  have h (j : Fin n) : avg (fun σ : Perm (Fin n) => f (σ j)) =
      avg (fun σ : Perm (Fin n) => f (σ i)) := by
    simpa using invariant (fun σ => f (σ i)) (swap i j)
  have t := avg_sum (fun (σ : Perm (Fin n)) j => f (σ j))
  simp only [Equiv.sum_comp,avg_const,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  exact t.symm

def off (f : Fin n → Fin n → ℝ) := (∑ i, ∑ j, f i j) - ∑ i, f i i

theorem uniform_two (f : Fin n → Fin n → ℝ) {i j : Fin n} (ne : i ≠ j) :
    (n:ℝ) * (n-1:ℝ) * avg (fun σ : Perm (Fin n) => f (σ i) (σ j)) = off f := by
  let F := fun i j => avg (fun σ : Perm (Fin n) => f (σ i) (σ j))
  have perm (τ : Perm (Fin n)) (i j) : F (τ i) (τ j) = F i j :=
    invariant (fun σ => f (σ i) (σ j)) τ
  have row (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) : F a b = F a c := by
    simpa [swap_apply_of_ne_of_ne ab ac] using (perm (swap b c) a b).symm
  have eq (a b : Fin n) (e : a ≠ b) : F a b = F i j := by
    have u := (swap a i).injective.ne e
    rw [swap_apply_left] at u
    rw [← perm (swap a i) a b,swap_apply_left,row _ _ _ u ne]
  have ht (a : Fin n) : ∑ b, F a b = (n-1:ℝ) * F i j + F a a := by
    rw [← sum_erase_add _ _ (mem_univ a)]
    congr 1
    rw [sum_congr rfl (g := fun _ => F i j) (fun b hb => eq _ _ (mem_erase.mp hb).1.symm),
      sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  have t : off F = off f := by
    unfold off F
    simp_rw [← avg_sum]
    have u (σ : Perm (Fin n)) : ∑ i, ∑ j, f (σ i) (σ j) = ∑ i, ∑ j, f i j := by
      simp_rw [Equiv.sum_comp σ (f _)]
      exact Equiv.sum_comp σ (fun i => ∑ j, f i j)
    have v (σ : Perm (Fin n)) : ∑ i, f (σ i) (σ i) = ∑ i, f i i :=
      Equiv.sum_comp σ (fun i => f i i)
    simp only [u,v,avg_const]
  rw [← t,off]
  simp only [ht,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold F
  ring

end EMG.Codebook
