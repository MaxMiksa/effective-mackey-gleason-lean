import EffectiveMackeyGleason.SpectralLaw
import Mathlib.Tactic

open Finset Equiv
noncomputable section
namespace EffectiveMackeyGleason.Matching

variable {n : ℕ}

def mate (σ : Perm (Fin n)) (i : Fin n) : Fin n := σ.symm (σ i).rev

theorem mate_twice (σ : Perm (Fin n)) (i : Fin n) : mate σ (mate σ i) = i := by
  simp [mate]

theorem fixed_unique (σ : Perm (Fin n)) {i j : Fin n}
    (hi : mate σ i = i) (hj : mate σ j = j) : i = j := by
  have h : (σ i).rev = σ i := by simpa [mate] using congrArg σ hi
  have g : (σ j).rev = σ j := by simpa [mate] using congrArg σ hj
  apply σ.injective
  apply Fin.ext
  have a := congrArg Fin.val h
  have b := congrArg Fin.val g
  simp [Fin.val_rev] at a b
  omega

def weight (α : Type) [Fintype α] : ℝ := 1 / (Fintype.card α : ℝ)

theorem weight_pos (α : Type) [Fintype α] [Nonempty α] : 0 < weight α := by
  unfold weight
  positivity

theorem total_weight (α : Type) [Fintype α] [Nonempty α] :
    ∑ _ : α, weight α = 1 := by
  have hp : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [weight,hp]

def prob (i j : Fin n) :=
  ∑ σ : Perm (Fin n), if mate σ i = j then weight (Perm (Fin n)) else 0

theorem prob_nonneg (i j : Fin n) : 0 ≤ prob i j := by
  apply sum_nonneg
  intro σ _
  split
  · exact (weight_pos _).le
  · exact le_rfl

theorem prob_perm (τ : Perm (Fin n)) (i j : Fin n) :
    prob (τ i) (τ j) = prob i j := by
  unfold prob
  rw [← Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ : Perm (Fin n) => if mate σ i = j then weight (Perm (Fin n)) else 0)]
  apply sum_congr rfl
  intro σ _
  change (if mate σ (τ i) = τ j then _ else _) = (if mate (σ*τ) i = j then _ else _)
  have he : mate (σ*τ) i = j ↔ mate σ (τ i) = τ j := by
    unfold mate
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    simp
  simp only [he]

theorem row_sum (i : Fin n) : ∑ j, prob i j = 1 := by
  unfold prob
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]
  exact total_weight _

theorem diagonal_sum (n : ℕ) : ∑ i : Fin n, prob i i ≤ 1 := by
  unfold prob
  rw [sum_comm,← total_weight (Perm (Fin n))]
  apply sum_le_sum
  intro σ _
  by_cases h : ∃ i, mate σ i = i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact if_neg (fun he => hj (fixed_unique σ he hi))
    · simp
  push_neg at h
  simpa [h] using (weight_pos (Perm (Fin n))).le

theorem diagonal_bound (i : Fin n) : (n:ℝ) * prob i i ≤ 1 := by
  have he : ∀ j : Fin n, prob j j = prob i i := fun j => by
    simpa using prob_perm (swap i j) i i
  calc
    _ = ∑ _ : Fin n, prob i i := by simp
    _ = ∑ j : Fin n, prob j j := sum_congr rfl (fun j _ => (he j).symm)
    _ ≤ 1 := diagonal_sum n

theorem off_equal {i j k : Fin n} (hj : i ≠ j) (hk : i ≠ k) :
    prob i j = prob i k := by
  simpa [swap_apply_of_ne_of_ne hj hk] using (prob_perm (swap j k) i j).symm

theorem prob_bound_degree {k : ℕ} (hk : 0 < k) (hn : k+1 ≤ n) (i j : Fin n) : prob i j ≤ 1/(k:ℝ) := by
  have hc : (k:ℝ)+1 ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (show (0:ℝ) < k by exact_mod_cast hk)]
  by_cases e : i = j
  · subst j
    nlinarith [diagonal_bound i,prob_nonneg i i]
  have he : ∑ k ∈ univ.erase i, prob i k = ((n:ℝ)-1)*prob i j := by
    rw [sum_congr rfl (g := fun _ => prob i j)
      (fun k hk => off_equal (mem_erase.mp hk).1.symm e),sum_const,card_erase_of_mem (mem_univ i)]
    simp [Nat.cast_sub (show 1 ≤ n by omega)]
  have hi := sum_erase_add univ (prob i) (mem_univ i)
  rw [he,row_sum] at hi
  nlinarith [prob_nonneg i i,prob_nonneg i j]

theorem prob_bound (hn : 63 ≤ n) (i j : Fin n) : prob i j ≤ 1/62 := by
  simpa using prob_bound_degree (k:=62) (by decide) hn i j

theorem average_entry (i : Fin n) (f : Fin n → ℝ) :
    ∑ σ : Perm (Fin n), weight (Perm (Fin n)) * f (mate σ i) =
      ∑ j, prob i j * f j := by
  unfold prob
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  simp [ite_mul]

theorem centered_row (a : Fin n → ℝ) (ha : ∑ j, a j = 0) (i : Fin n) :
    ∑ j, prob i j * (if i = j then 0 else a i*a j) ≤ 0 := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [if_true,mul_zero,add_zero]
  by_cases h : ∃ k, i ≠ k
  · obtain ⟨k,hk⟩ := h
    have he : ∑ j ∈ univ.erase i, a j = -a i := by
      linarith [sum_erase_add univ a (mem_univ i)]
    calc
      _ = ∑ j ∈ univ.erase i, prob i k * (a i*a j) := by
        apply sum_congr rfl
        intro j hj
        have hn := (mem_erase.mp hj).1.symm
        rw [if_neg hn,off_equal hn hk]
      _ = -(prob i k * (a i)^2) := by rw [← mul_sum,← mul_sum,he]; ring
      _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (prob_nonneg _ _) (sq_nonneg _))
  push_neg at h
  apply sum_nonpos
  intro j _
  rw [if_pos (h j),mul_zero]

theorem random_matching_degree {k : ℕ} (hk : 0 < k) (hn : k+1 ≤ n) (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (D : Fin n → Fin n → ℝ) (hD : ∀ i j, 0 ≤ D i j)
    (q : Perm (Fin n) → ℝ) (η : ℝ)
    (h : ∀ σ, q σ ≤ (∑ i, (D i (mate σ i) +
      if i = mate σ i then 0 else a i*a (mate σ i))) + η) :
    ∑ σ, weight (Perm (Fin n)) * q σ ≤ (∑ i, ∑ j, D i j)/(k:ℝ) + η := by
  let f := fun i j => D i j + if i = j then 0 else a i*a j
  have row : ∀ i, ∑ σ : Perm (Fin n), weight (Perm (Fin n)) * f i (mate σ i) ≤
      (∑ j, D i j)/(k:ℝ) := by
    intro i
    rw [average_entry]
    unfold f
    simp only [mul_add,sum_add_distrib]
    refine add_le_of_le_of_nonpos ?_ (centered_row a ha i)
    rw [sum_div]
    apply sum_le_sum
    intro j _
    simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using
      mul_le_mul_of_nonneg_right (prob_bound_degree hk hn i j) (hD i j)
  calc
    _ ≤ ∑ σ : Perm (Fin n), weight (Perm (Fin n)) * ((∑ i, f i (mate σ i)) + η) :=
      sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (h σ) (weight_pos _).le)
    _ = (∑ i, ∑ σ : Perm (Fin n), weight (Perm (Fin n)) * f i (mate σ i)) + η := by
      simp only [mul_add,sum_add_distrib,← sum_mul,total_weight,one_mul,mul_sum]
      rw [sum_comm]
    _ ≤ _ := by rw [sum_div]; exact add_le_add (sum_le_sum (fun i _ => row i)) le_rfl

theorem random_matching (hn : 63 ≤ n) (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (D : Fin n → Fin n → ℝ) (hD : ∀ i j, 0 ≤ D i j)
    (q : Perm (Fin n) → ℝ) (η : ℝ)
    (h : ∀ σ, q σ ≤ (∑ i, (D i (mate σ i) +
      if i = mate σ i then 0 else a i*a (mate σ i))) + η) :
    ∑ σ, weight (Perm (Fin n)) * q σ ≤ (∑ i, ∑ j, D i j)/62 + η := by
  simpa using random_matching_degree (k:=62) (by decide) hn a ha D hD q η h

def flip {α : Type} [DecidableEq α] (i : α) : Perm (α → Bool) where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

def sign {α : Type} (s : α → Bool) (i : α) : ℝ := if s i then 1 else -1

theorem sign_average {α : Type} [Fintype α] [DecidableEq α] (i j : α) :
    ∑ s : α → Bool, weight (α → Bool) * (sign s i * sign s j) =
      if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    have hs : ∀ s : α → Bool, sign s i * sign s i = 1 := by
      intro s
      unfold sign
      split <;> norm_num
    simp only [hs,mul_one,total_weight,if_true]
  rw [if_neg he]
  let f := fun s : α → Bool => weight (α → Bool) * (sign s i * sign s j)
  have hi : ∀ s, f (flip i s) = -f s := by
    intro s
    unfold f sign
    cases h : s i <;> cases k : s j <;> simp [flip,Ne.symm he,h,k]
  have h := Equiv.sum_comp (flip i) f
  simp only [hi,sum_neg_distrib] at h
  change ∑ s, f s = 0
  linarith

def tag (σ : Perm (Fin n)) (i : Fin n) := min i (mate σ i)

theorem tag_mate (σ : Perm (Fin n)) (i : Fin n) : tag σ (mate σ i) = tag σ i := by
  unfold tag
  rw [mate_twice,min_comm]

theorem tag_eq (σ : Perm (Fin n)) (i j : Fin n) :
    tag σ i = tag σ j ↔ j = i ∨ j = mate σ i := by
  constructor
  · unfold tag
    rcases le_total i (mate σ i) with hi | hi <;>
      rcases le_total j (mate σ j) with hj | hj
    · rw [min_eq_left hi,min_eq_left hj]
      exact fun h => Or.inl h.symm
    · rw [min_eq_left hi,min_eq_right hj]
      intro h
      exact Or.inr (by rw [h,mate_twice])
    · rw [min_eq_right hi,min_eq_left hj]
      exact fun h => Or.inr h.symm
    · rw [min_eq_right hi,min_eq_right hj]
      intro h
      exact Or.inl (by simpa [mate_twice] using congrArg (mate σ) h.symm)
  rintro (rfl | rfl)
  · rfl
  · exact (tag_mate _ _).symm

def quadratic (σ : Perm (Fin n)) (C : Fin n → Fin n → ℝ) (s : Fin n → Bool) :=
  ∑ i, ∑ j, (sign s (tag σ i)*sign s (tag σ j))*C i j

theorem signs_cancel (σ : Perm (Fin n)) (C : Fin n → Fin n → ℝ) :
    ∑ s, weight (Fin n → Bool) * quadratic σ C s =
      ∑ i, (C i i + if i = mate σ i then 0 else C i (mate σ i)) := by
  unfold quadratic
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← mul_assoc _ _ (C i _),← sum_mul,sign_average,tag_eq]
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [true_or,if_true,one_mul]
  rw [add_comm]
  congr 1
  calc
    _ = ∑ j ∈ univ.erase i, if j = mate σ i then C i j else 0 := by
      apply sum_congr rfl
      intro j hj
      simp [(mem_erase.mp hj).1]
    _ = _ := by
      rw [sum_ite_eq']
      by_cases he : i = mate σ i
      · simp [← he]
      · simp [he,Ne.symm he]

/-- Energies are normalized by block count; diagonal means by its square root. -/
theorem signed_matching_degree {k : ℕ} (hk : 0 < k) (hn : k+1 ≤ n) (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (D : Fin n → Fin n → ℝ) (hD : ∀ i j, 0 ≤ D i j)
    (C : Perm (Fin n) → Fin n → Fin n → ℝ) (err : Perm (Fin n) → Fin n → ℝ)
    (η : ℝ) (herr : ∀ σ, ∑ i, err σ i ≤ η)
    (fixed : ∀ σ i, i = mate σ i → C σ i i ≤ D i i + err σ i)
    (cross : ∀ σ i, i ≠ mate σ i → C σ i i ≤ D i (mate σ i))
    (diag : ∀ σ i, i ≠ mate σ i → C σ i (mate σ i) ≤ a i*a (mate σ i) + err σ i) :
    ∑ σ, weight (Perm (Fin n)) * (∑ s, weight (Fin n → Bool) * quadratic σ (C σ) s)
      ≤ (∑ i, ∑ j, D i j)/(k:ℝ) + η := by
  refine random_matching_degree hk hn a ha D hD _ η ?_
  intro σ
  rw [signs_cancel]
  refine le_trans ?_ (add_le_add le_rfl (herr σ))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i = mate σ i
  · rw [if_pos hi,if_pos hi,← hi,add_zero,add_zero]
    exact fixed σ i hi
  rw [if_neg hi,if_neg hi]
  linarith [cross σ i hi,diag σ i hi]

theorem signed_matching (hn : 63 ≤ n) (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (D : Fin n → Fin n → ℝ) (hD : ∀ i j, 0 ≤ D i j)
    (C : Perm (Fin n) → Fin n → Fin n → ℝ) (err : Perm (Fin n) → Fin n → ℝ)
    (η : ℝ) (herr : ∀ σ, ∑ i, err σ i ≤ η)
    (fixed : ∀ σ i, i = mate σ i → C σ i i ≤ D i i + err σ i)
    (cross : ∀ σ i, i ≠ mate σ i → C σ i i ≤ D i (mate σ i))
    (diag : ∀ σ i, i ≠ mate σ i → C σ i (mate σ i) ≤ a i*a (mate σ i) + err σ i) :
    ∑ σ, weight (Perm (Fin n)) * (∑ s, weight (Fin n → Bool) * quadratic σ (C σ) s)
      ≤ (∑ i, ∑ j, D i j)/62 + η := by
  simpa using signed_matching_degree (k:=62) (by decide) hn a ha D hD C err η herr fixed cross diag

theorem tail_offset {δ z m : ℝ} (hd1 : δ < 1)
    (hz : |z| ≤ δ) (he : (1-δ)*m + z = 0) : |m| ≤ δ/(1-δ) := by
  rw [le_div_iff₀ (by linarith),mul_comm,← abs_of_nonneg (show 0 ≤ 1-δ by linarith),
    ← abs_mul,show (1-δ)*m = -z by linarith,abs_neg]
  exact hz

section Expansion
variable {A : Type*} [Ring A]

def signedSum (σ : Perm (Fin n)) (U : Fin n → A) (s : Fin n → Bool) :=
  ∑ i, if s (tag σ i) then U i else -U i

theorem trace_quadratic (τ : A →+ ℝ) (y : A) (σ : Perm (Fin n))
    (U : Fin n → A) (s : Fin n → Bool) :
    τ (y*signedSum σ U s*y*signedSum σ U s) =
    quadratic σ (fun i j => τ (y*U i*y*U j)) s := by
  unfold signedSum quadratic
  simp only [mul_sum,sum_mul,map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases hi : s (tag σ i) <;> cases hj : s (tag σ j) <;>
    simp [sign,hi,hj]

theorem signed_involution (σ : Perm (Fin n)) (U : Fin n → A)
    (orth : ∀ i j, j ≠ mate σ i → U i * U j = 0)
    (total : ∑ i, U i * U (mate σ i) = 1) (s : Fin n → Bool) :
    signedSum σ U s * signedSum σ U s = 1 := by
  unfold signedSum
  rw [sum_mul,← total]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_eq_single (mate σ i)]
  · rw [tag_mate]
    cases h : s (tag σ i) <;> simp
  · intro j _ hj
    cases hi : s (tag σ i) <;> cases hk : s (tag σ j) <;> simp [orth i j hj]
  · simp

end Expansion

theorem off_uniform {i j k l : Fin n} (hi : i ≠ j) (hk : k ≠ l) :
    prob i j = prob k l := by
  have hn : swap i k i ≠ swap i k j := (swap i k).injective.ne hi
  rw [swap_apply_left] at hn
  rw [← prob_perm (swap i k) i j,swap_apply_left]
  exact off_equal hn hk

theorem off_sum (a : Fin n → ℝ) {k l : Fin n} (hk : k ≠ l) :
    ∑ i, ∑ j, prob i j * (if i = j then 0 else a i*a j) =
      prob k l * ((∑ i, a i)^2 - ∑ i, (a i)^2) := by
  rw [sq,sum_mul,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_erase_add _ _ (mem_univ i),mul_sum,← sum_erase_add univ (fun j => a i*a j) (mem_univ i)]
  simp only [if_true,mul_zero,add_zero,sq,add_sub_cancel_right,mul_sum]
  apply sum_congr rfl
  intro j hj
  have he := (mem_erase.mp hj).1.symm
  rw [if_neg he,off_uniform he hk]

theorem bias_bound (hn : 63 ≤ n) (a : Fin n → ℝ) {k l : Fin n} (hk : k ≠ l) :
    ∑ i, ∑ j, prob i j * (if i = j then 0 else a i*a j) ≤
      (∑ i, a i)^2 / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : ∑ j ∈ univ.erase k, prob k j = ((n:ℝ)-1)*prob k l := by
    rw [sum_congr rfl (g := fun _ => prob k l)
      (fun j hj => off_equal (mem_erase.mp hj).1.symm hk),sum_const,card_erase_of_mem (mem_univ k)]
    simp [Nat.cast_sub (show 1 ≤ n by omega)]
  have hi := sum_erase_add univ (prob k) (mem_univ k)
  rw [he,row_sum] at hi
  let μ := (∑ i, a i)/(n:ℝ)
  have hμ : (n:ℝ)*μ = ∑ i, a i := by unfold μ; field_simp
  have hvar : 0 ≤ ∑ i, (a i - μ)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hvar
  have hcs : (∑ i, a i)^2/(n:ℝ) ≤ ∑ i, (a i)^2 := by
    rw [show (∑ i, a i)^2/(n:ℝ) = (∑ i, a i)*μ by unfold μ; ring]
    linarith [congrArg (fun z => z*μ) hμ]
  rw [off_sum a hk]
  have hp := prob_nonneg k l
  have ht : ((n:ℝ)-1)*prob k l ≤ 1 := by linarith [prob_nonneg k k]
  have hsq : 0 ≤ (∑ i, a i)^2/(n:ℝ) := by positivity
  have hz : (n:ℝ)*((∑ i, a i)^2/(n:ℝ)) = (∑ i, a i)^2 := by field_simp
  linarith [mul_le_mul_of_nonneg_right ht hsq,mul_le_mul_of_nonneg_left hcs hp,
    congrArg (fun z => z*prob k l) hz]
