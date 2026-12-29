import EffectiveMackeyGleason.IntegralFlow

noncomputable section
namespace EMG.TightCharge
open Finset IntegralFlow

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def Expansion (s t : E → V) : Prop :=
  ∀ S : Finset V, min (S.card : ℤ) (Sᶜ.card : ℤ) ≤ capacity s t S + capacity t s S

omit [Fintype V] in
theorem divergence (s t : E → V) (S : Finset V) :
    (∑ v ∈ S, (incoming s v - incoming t v)) = capacity s t S - capacity t s S := by
  rw [sum_sub_distrib,incoming_sum,incoming_sum,capacity,capacity,← sum_sub_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : s i ∈ S <;> by_cases b : t i ∈ S <;> simp [a,b]

theorem cut_bound (s t : E → V) (gap : Expansion s t) (b : V → ℤ)
    (hz : ∑ v, b v = 0)
    (localBound : ∀ v, |2*b v - (incoming s v - incoming t v)| ≤ 1)
    (S : Finset V) : ∑ v ∈ S, b v ≤ capacity s t S := by
  let w := fun v => 2*b v - (incoming s v - incoming t v)
  have total : ∑ v, w v = 0 := by
    unfold w
    rw [sum_sub_distrib,← mul_sum,hz,sum_sub_distrib,incoming_sum,incoming_sum]
    simp
  have small (T : Finset V) : |∑ v ∈ T, w v| ≤ (T.card : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := T) (fun v _ => localBound v)
  have h : ∑ v ∈ S, w v ≤ min (S.card : ℤ) (Sᶜ.card : ℤ) := by
    have h₁ := abs_le.mp (small S)
    have h₂ := abs_le.mp (small Sᶜ)
    have hs := sum_add_sum_compl S w
    exact le_min h₁.2 (by omega)
  have k := h.trans (gap S)
  unfold w at k
  rw [sum_sub_distrib,← mul_sum,divergence] at k
  omega

theorem orient (s t : E → V) (gap : Expansion s t)
    (deg : ∀ v, 5 ≤ incoming s v + incoming t v ∧ incoming s v + incoming t v ≤ 7)
    (size : Fintype.card E = 3 * Fintype.card V) :
    ∃ p q : E → V, Expansion p q ∧ (∀ v, incoming p v = 3) ∧
      ∀ v, incoming q v = incoming s v + incoming t v - 3 := by
  let b := fun v => 3 - incoming t v
  have hz : ∑ v, b v = 0 := by
    unfold b
    rw [sum_sub_distrib,incoming_sum]
    simp [size,mul_comm]
  obtain ⟨x,hx,h⟩ := of_cuts s t b hz (cut_bound s t gap b hz (by
    intro v
    have := deg v
    unfold b
    rw [abs_le]
    omega))
  let p := fun i => if x i = 1 then s i else t i
  let q := fun i => if x i = 1 then t i else s i
  have hp (v) : incoming p v = 3 := by
    have eq : incoming p v - incoming t v =
        (∑ i, if s i = v then (x i : ℤ) else 0) -
        (∑ i, if t i = v then (x i : ℤ) else 0) := by
      rw [incoming,incoming,← sum_sub_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      have : x i = 0 ∨ x i = 1 := by have := hx i; omega
      rcases this with a|a <;> simp [p,a]
    rw [h] at eq
    unfold b at eq
    omega
  refine ⟨p,q,?_,hp,?_⟩
  · intro S
    apply (gap S).trans_eq
    unfold capacity
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : x i = 1 <;> simp [p,q,h,add_comm]
  · intro v
    have eq : incoming p v + incoming q v = incoming s v + incoming t v := by
      unfold incoming
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : x i = 1 <;> simp [p,q,h,add_comm]
    rw [hp] at eq
    omega

abbrev Node (n : ℕ) := Fin n ⊕ Fin n
abbrev Edge (n : ℕ) := Fin (6*n)

structure Mixed (n : ℕ) where
  s : Edge n → Node n
  t : Edge n → Node n
  left : ∀ i, incoming s (.inl i) + incoming t (.inl i) = 5
  right : ∀ i, incoming s (.inr i) + incoming t (.inr i) = 7
  gap : Expansion s t

def Family : Prop := ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Nonempty (Mixed n)

variable {n : ℕ}

theorem Mixed.direct (G : Mixed n) :
    ∃ p q : Edge n → Node n, Expansion p q ∧ (∀ v, incoming p v = 3) ∧
      (∀ i, incoming q (.inl i) = 2) ∧ (∀ j, incoming q (.inr j) = 4) := by
  obtain ⟨p,q,h,a,b⟩ := orient G.s G.t G.gap (by
    rintro (i|i) <;> simp [G.left,G.right]) (by simp [Node,Edge]; omega)
  exact ⟨p,q,h,a,fun i => by rw [b,G.left]; decide,fun j => by rw [b,G.right]; decide⟩

theorem route {p q : Edge n → Node n} (gap : Expansion p q)
    (out : ∀ v, incoming p v = 3) (l : ∀ i, incoming q (.inl i) = 2)
    (r : ∀ i, incoming q (.inr i) = 4)
    (a b : Fin n → ℕ) (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (eq : ∑ i, a i = ∑ i, b i) :
    ∃ x : Edge n → ℕ, (∀ i, x i ≤ 1) ∧ ∀ v,
      (∑ i, if p i = v then (x i : ℤ) else 0) -
      (∑ i, if q i = v then (x i : ℤ) else 0) =
        Sum.elim (fun i => (a i : ℤ)) (fun i => -(b i : ℤ)) v := by
  let w : Node n → ℤ := Sum.elim (fun i => (a i : ℤ)) (fun i => -(b i : ℤ))
  have hz : ∑ v, w v = 0 := by
    rw [Fintype.sum_sum_type]
    simp [w,← Nat.cast_sum,eq]
  apply of_cuts p q w hz
  apply cut_bound p q gap w hz
  rintro (i|i)
  · simp only [w,Sum.elim_inl,out,l,abs_le]
    have := ha i
    omega
  · simp only [w,Sum.elim_inr,out,r,abs_le]
    have := hb i
    omega

end EMG.TightCharge
