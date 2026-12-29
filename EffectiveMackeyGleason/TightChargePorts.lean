import EffectiveMackeyGleason.TightChargeGraph
import EffectiveMackeyGleason.Boolean

noncomputable section
namespace EMG.TightCharge
open Finset IntegralFlow
open scoped Classical
open Boolean (Almost count mark port_cost fill)

universe u
variable {α : Type*} {I J : Type u} {f : Set α → ℝ} {e : ℝ} {n : ℕ}

theorem left_cost {U V : Type} [Fintype U] [Fintype V] (hu : Fintype.card U = 2) (hv : Fintype.card V = 3) (d : Almost f e) (S : Set α) (P : U → Set α) (Q : V → Set α)
    (h : ∀ a, (if a ∈ S then 1 else 0) + count P a = count Q a) :
    |f S + (∑ i, f (P i)) - ∑ j, f (Q j)| ≤ (7 + 5 * mark S) * e := by
  by_cases hs : S = ∅
  · subst S
    have b := port_cost d P Q (by simpa using h)
    norm_num [hu,hv,d.zero,mark] at b ⊢
    exact b
  · let T : Option (U) → Set α := fun i => i.elim S P
    have b := port_cost d T Q (by intro a; unfold count; rw [Fintype.sum_option]; exact h a)
    norm_num [hu,hv,T,Fintype.sum_option,mark,hs] at b ⊢
    exact b

theorem right_cost {U V : Type} [Fintype U] [Fintype V] (hu : Fintype.card U = 3) (hv : Fintype.card V = 4) (d : Almost f e) (S : Set α) (P : U → Set α) (Q : V → Set α)
    (h : ∀ a, (if a ∈ S then 1 else 0) + count P a = count Q a) :
    |f S + (∑ i, f (P i)) - ∑ j, f (Q j)| ≤ (17 + 7 * mark S) * e := by
  by_cases hs : S = ∅
  · subst S
    have b := port_cost d P Q (by simpa using h)
    norm_num [hu,hv,d.zero,mark] at b ⊢
    exact b
  · let T : Option (U) → Set α := fun i => i.elim S P
    have b := port_cost d T Q (by intro a; unfold count; rw [Fintype.sum_option]; exact h a)
    norm_num [hu,hv,T,Fintype.sum_option,mark,hs] at b ⊢
    exact b


theorem ports (p : Edge n → Node n) (v : Node n) :
    (Fintype.card {i // p i = v} : ℤ) = incoming p v := by
  rw [Fintype.card_subtype,card_filter,Nat.cast_sum]
  simp [incoming]

theorem routed (G : Mixed n) (d : Almost f e) (S T : Fin n → Set α)
    (h : ∀ a, count S a = count T a) :
    |(∑ i, f (S i)) - ∑ i, f (T i)| ≤
      (24*n + 5*(∑ i, mark (S i)) + 7*(∑ i, mark (T i))) * e := by
  obtain ⟨p,q,gap,out,l,r⟩ := G.direct
  choose x hx he using fun a => route gap out l r
    (fun i => if a ∈ S i then 1 else 0) (fun i => if a ∈ T i then 1 else 0)
    (by intro i; dsimp; split <;> simp) (by intro i; dsimp; split <;> simp) (h a)
  let X := fun i => {a | x a i = 1}
  let P := fun (u : Edge n → Node n) v (i : {i // u i = v}) => X i.val
  let F := fun u v => ∑ i, f (P u v i)
  have cancel (u) : ∑ v, F u v = ∑ i, f (X i) :=
    Fintype.sum_fiberwise u (fun i => f (X i))
  have cx (u : Edge n → Node n) (v) (a) :
      (count (P u v) a : ℤ) = ∑ i, if u i = v then (x a i : ℤ) else 0 := by
    rw [← sum_filter,sum_subtype _ (by simp : ∀ i, i ∈ univ.filter (fun j => u j = v) ↔ u i = v),
      count,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : x a i.val = 1
    · simp [P,X,hi]
    · have z : x a i.val = 0 := by have := hx a i.val; omega
      simp [P,X,z]
  have co (v) : Fintype.card {i // p i = v} = 3 := by exact_mod_cast (ports p v).trans (out v)
  have left (i : Fin n) :
      |f (S i) + F q (.inl i) - F p (.inl i)| ≤ (7 + 5*mark (S i))*e := by
    apply left_cost (by exact_mod_cast (ports q (.inl i)).trans (l i)) (co _) d (S i)
      (P q (.inl i)) (P p (.inl i))
    intro a
    have k := he a (.inl i)
    rw [← cx,← cx,Sum.elim_inl] at k
    omega
  have right (i : Fin n) :
      |f (T i) + F p (.inr i) - F q (.inr i)| ≤ (17 + 7*mark (T i))*e := by
    apply right_cost (co _) (by exact_mod_cast (ports q (.inr i)).trans (r i)) d (T i)
      (P p (.inr i)) (P q (.inr i))
    intro a
    have k := he a (.inr i)
    rw [← cx,← cx,Sum.elim_inr] at k
    omega
  have a := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => left i)
  have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => right i)
  have c := (cancel p).trans (cancel q).symm
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at c
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,abs_le] at a b
  apply abs_le.mpr
  constructor <;> linarith only [a,b,c]

theorem integer_budget [Fintype I] [Fintype J] (G : Family) (d : Almost f e)
    (P : I → Set α) (Q : J → Set α) (h : ∀ a, count P a = count Q a)
    (m : ℕ) (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ m) :
    |(∑ i, f (P i)) - ∑ j, f (Q j)| ≤
      (24*m+5*Fintype.card I+7*(Fintype.card J : ℝ))*e := by
  by_cases hm : m = 0
  · subst m
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hj)
    simp
  have mp := Nat.pos_of_ne_zero hm
  by_contra! fail
  have gap := sub_pos.mpr fail
  obtain ⟨N,hN⟩ := exists_nat_gt (24*m*e / (|(∑ i, f (P i)) - ∑ j, f (Q j)| -
    (24*m+5*Fintype.card I+7*(Fintype.card J : ℝ))*e) : ℝ)
  obtain ⟨n,hn,⟨R⟩⟩ := G (N*m)
  let k := n / m
  have kp : N ≤ k := (Nat.le_div_iff_mul_le mp).mpr hn.le
  have km : k * m ≤ n := Nat.div_mul_le_self n m
  have kn : n ≤ k*m + m := by
    have u := Nat.mod_add_div n m
    rw [mul_comm m] at u
    change n ≤ n / m * m + m
    have := Nat.mod_lt n mp
    omega
  obtain ⟨S,hs,hs'⟩ := fill P k ((Nat.mul_le_mul_left k hi).trans km)
  obtain ⟨T,ht,ht'⟩ := fill Q k ((Nat.mul_le_mul_left k hj).trans km)
  have b := routed R d S T (by intro a; rw [hs,ht,h])
  have z : mark (∅ : Set α) = 0 := by simp [mark]
  rw [hs' f d.zero, ht' f d.zero, ← mul_sub, abs_mul, Nat.abs_cast, hs' mark z, ht' mark z] at b
  have bound {L : Type u} [Fintype L] (U : L → Set α) :
      ∑ i, mark (U i) ≤ (Fintype.card L : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ =>
      show mark (U i) ≤ (1 : ℝ) by unfold mark; split <;> norm_num)
  have hn' : (n : ℝ) ≤ k * (m : ℝ) + m := by exact_mod_cast kn
  have bi := mul_le_mul_of_nonneg_left (bound P) (Nat.cast_nonneg (α := ℝ) k)
  have bj := mul_le_mul_of_nonneg_left (bound Q) (Nat.cast_nonneg (α := ℝ) k)
  have hs := (div_lt_iff₀ gap).mp (hN.trans_le (Nat.cast_le.mpr kp))
  linarith only [b,hs,mul_le_mul_of_nonneg_right hn' d.pos,mul_le_mul_of_nonneg_right bi d.pos,
    mul_le_mul_of_nonneg_right bj d.pos]

theorem balanced_lists [Fintype I] [Fintype J] (G : Family) (d : Almost f e)
    (P : I → Set α) (Q : J → Set α) (h : ∀ a, count P a = count Q a)
    (same : Fintype.card J = Fintype.card I) :
    |(∑ i, f (P i)) - ∑ j, f (Q j)| ≤ 18*e*(Fintype.card I+(Fintype.card J : ℝ)) := by
  have k := integer_budget G d P Q h _ le_rfl same.le
  rw [same] at k ⊢
  linarith only [k]

theorem integer_lists [Fintype I] [Fintype J] (G : Family) (d : Almost f e)
    (P : I → Set α) (Q : J → Set α) (h : ∀ a, count P a = count Q a) :
    |(∑ i, f (P i)) - ∑ j, f (Q j)| ≤
      29 * e * (Fintype.card I + (Fintype.card J : ℝ)) := by
  have aux {U V : Type u} [Fintype U] [Fintype V] (A : U → Set α) (B : V → Set α)
      (eq : ∀ a, count A a = count B a) (le : Fintype.card V ≤ Fintype.card U) :
      |(∑ i, f (A i)) - ∑ j, f (B j)| ≤
        29 * e * (Fintype.card U + (Fintype.card V : ℝ)) := by
    have k := integer_budget G d A B eq _ le_rfl le
    linarith only [k,mul_nonneg (Nat.cast_nonneg (Fintype.card V)) d.pos]
  rcases le_total (Fintype.card J) (Fintype.card I) with le|le
  · exact aux P Q h le
  · rw [abs_sub_comm,add_comm (Fintype.card I : ℝ)]
    exact aux Q P (fun a => (h a).symm) le

theorem repeated [Fintype I] (G : Family) (d : Almost f e)
    (P : I → Set α) (u v : I → ℕ)
    (h : ∀ a, (∑ i, if a ∈ P i then u i else 0) = ∑ i, if a ∈ P i then v i else 0) :
    |(∑ i, (u i : ℝ) * f (P i)) - ∑ i, (v i : ℝ) * f (P i)| ≤
      29 * e * ((∑ i, (u i : ℝ)) + ∑ i, (v i : ℝ)) := by
  let R (w : I → ℕ) (i : Σ j, Fin (w j)) := P i.1
  have hc (w : I → ℕ) (a : α) : count (R w) a = ∑ i, if a ∈ P i then w i else 0 := by
    unfold count
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    by_cases ha : a ∈ P i <;> simp [R,ha]
  have b := integer_lists G d (R u) (R v) (by intro a; rw [hc,hc,h])
  simpa [R,Fintype.sum_sigma,Fintype.card_sigma] using b

theorem signed [Fintype I] (G : Family) (d : Almost f e) (P : I → Set α) (z : I → ℤ)
    (h : ∀ a, (∑ i, if a ∈ P i then (z i : ℝ) else 0) = 0) :
    |∑ i, (z i : ℝ) * f (P i)| ≤ 29 * e * ∑ i, |(z i : ℝ)| := by
  let u := fun i => (z i).toNat
  let v := fun i => (-z i).toNat
  have sub (i) : (u i : ℝ) - v i = z i := by exact_mod_cast Int.toNat_sub_toNat_neg (z i)
  have add (i) : (u i : ℝ) + v i = |(z i : ℝ)| := by
    rw [← Nat.cast_add, ← Int.cast_abs]
    unfold u v
    rw [Int.toNat_add_toNat_neg_eq_natAbs, ← Int.cast_natAbs]
  have b := repeated G d P u v (by
    intro a
    apply Nat.cast_injective (R := ℝ)
    rw [← sub_eq_zero, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl ?_) (h a)
    intro i _
    by_cases ha : a ∈ P i <;> simp [ha, sub])
  simpa only [← sum_sub_distrib, ← sum_add_distrib, ← sub_mul, sub, add] using b

end EMG.TightCharge
