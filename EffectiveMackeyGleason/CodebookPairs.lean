import EffectiveMackeyGleason.CodebookUniform

noncomputable section
namespace EMG.Codebook
open Finset Equiv Matrix
open EffectiveMackeyGleason.Matching (Mat cell cell_mul cell_trace tr sign sign_average weight)
variable {n : ℕ}

def partner (i : Fin n) : Fin n :=
  if i.val < fixed n then i else ⟨n-1-(i.val-fixed n),by omega⟩

theorem twice (i : Fin n) : partner (partner i) = i := by
  apply Fin.ext
  unfold partner
  split_ifs <;> simp only [Fin.val_mk] at * <;> omega

theorem partner_eq (hn : 124 ≤ n) (i : Fin n) : partner i = i ↔ i.val < fixed n := by
  have h := (ranks hn).1
  by_cases u : i.val < fixed n
  · simp [partner,u]
  · rw [partner,if_neg u,Fin.ext_iff]
    change n-1-(i.val-fixed n) = i.val ↔ _
    omega

theorem fixed_count (hn : 124 ≤ n) :
    (univ.filter fun i : Fin n => partner i = i).card = fixed n := by
  let l : Fin n := ⟨fixed n,by have := fixed_le n; omega⟩
  have h : (univ.filter fun i : Fin n => partner i = i) = Iio l := by
    ext i
    simp [partner_eq hn,l,Fin.lt_def]
  rw [h,Fin.card_Iio]

def label (i : Fin n) : Option (Fin n) :=
  if partner i = i then none else some (min i (partner i))

theorem label_partner (i : Fin n) : label (partner i) = label i := by
  simp [label,twice,eq_comm,min_comm]

theorem label_cases {i j : Fin n} (h : label i = label j) :
    i = j ∨ partner i = j ∨ (partner i = i ∧ partner j = j) := by
  unfold label at h
  split_ifs at h <;> simp_all
  have e : min i (partner i) = min j (partner j) := h
  rcases min_choice i (partner i) with a | a <;>
    rcases min_choice j (partner j) with b | b <;> rw [a,b] at e
  · exact Or.inl e
  · exact Or.inr (by rw [e,twice])
  · exact Or.inr e
  · exact Or.inl (by simpa [twice] using congrArg partner e)

abbrev Signs (n : ℕ) := Option (Fin n) → Bool

def block (σ : Perm (Fin n)) (i : Fin n) : Mat n := cell (σ (partner i)) (σ i)

def reflection (σ : Perm (Fin n)) (s : Signs n) : Mat n :=
  ∑ i, if s (label i) then block σ i else -block σ i

theorem reflection_sq (σ : Perm (Fin n)) (s : Signs n) :
    reflection σ s * reflection σ s = 1 := by
  have total : ∑ i, block σ i * block σ (partner i) = 1 := by
    ext a b
    rw [Matrix.sum_apply]
    have u : ∑ i, (if b = σ (partner i) then if a = σ (partner i) then (1:ℂ) else 0 else 0)
        = (1 : Mat n) a b := by
      let e : Perm (Fin n) := ⟨partner,partner,twice,twice⟩
      change (∑ i, if b = σ (e i) then if a = σ (e i) then (1:ℂ) else 0 else 0) = _
      rw [Equiv.sum_comp e (fun i => if b = σ i then if a = σ i then (1:ℂ) else 0 else 0),
        Equiv.sum_comp σ (fun i => if b = i then if a = i then (1:ℂ) else 0 else 0)]
      simp [Matrix.one_apply,eq_comm]
    simp only [block,cell_mul,twice]
    simp [cell,ite_and,and_comm] at u ⊢
    exact u
  unfold reflection
  rw [sum_mul,← total]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_eq_single (partner i)]
  · rw [label_partner]
    cases h : s (label i) <;> simp
  · intro j _ hj
    have a : i ≠ partner j := fun e => hj (by rw [e,twice])
    have z : block σ i * block σ j = 0 := by
      ext u v
      rw [block,block,cell_mul]
      simp [cell,a.symm]
    cases hi : s (label i) <;> cases hk : s (label j) <;> simp [z]
  · simp

theorem reflection_star (σ : Perm (Fin n)) (s : Signs n) :
    (reflection σ s).IsHermitian := by
  let e : Perm (Fin n) := ⟨partner,partner,twice,twice⟩
  let F := fun i => if s (label i) then block σ i else -block σ i
  change (∑ i, F i)ᴴ = ∑ i, F i
  rw [conjTranspose_sum,← Equiv.sum_comp e F]
  apply sum_congr rfl
  intro i _
  have h : (block σ i)ᴴ = block σ (partner i) := by
    ext u v
    simp [block,conjTranspose_apply,cell,twice]
    split_ifs <;> simp_all
  change (F i)ᴴ = F (partner i)
  simp [F,label_partner,apply_ite Matrix.conjTranspose,h]

end EMG.Codebook
