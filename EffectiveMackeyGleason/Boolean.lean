import EffectiveMackeyGleason.Fields
import EffectiveMackeyGleason.RegularGraph

noncomputable section
namespace EMG.Boolean
open Finset
open scoped Classical

universe u
variable {α : Type*} {I J : Type u} {f : Set α → ℝ} {e : ℝ}

structure Almost (f : Set α → ℝ) (e : ℝ) : Prop where
  pos : 0 ≤ e
  zero : f ∅ = 0
  add : ∀ s t, Disjoint s t → |f (s ∪ t) - f s - f t| ≤ e

theorem split_cost (d : Almost f e) (P : J → Set α)
    (h : ∀ j k, j ≠ k → Disjoint (P j) (P k)) (s : Finset J) :
    |f (⋃ j ∈ s, P j) - ∑ j ∈ s, f (P j)| ≤ ((s.card - 1 : ℕ) : ℝ) * e := by
  induction s using Finset.induction_on with
  | empty => simp [d.zero]
  | @insert j s hj ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hd : Disjoint (P j) (⋃ k ∈ s, P k) := by
      refine Set.disjoint_left.mpr fun a ha hb => ?_
      obtain ⟨k,hk,hb⟩ := Set.mem_iUnion₂.mp hb
      exact Set.disjoint_left.mp (h j k (by rintro rfl; contradiction)) ha hb
    have hc := card_pos.mpr hs
    rw [Finset.set_biUnion_insert, sum_insert hj, card_insert_of_not_mem hj, Nat.add_sub_cancel]
    rw [Nat.cast_sub hc, Nat.cast_one, sub_mul, one_mul] at ih
    have ht := abs_le.mp (d.add _ _ hd)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ih).1], by linarith [(abs_le.mp ih).2]⟩

def count [Fintype I] (P : I → Set α) (a : α) : ℕ :=
  ∑ i, if a ∈ P i then 1 else 0

theorem match_ports [Fintype I] [Fintype J] (P : I → Set α) (Q : J → Set α)
    (h : ∀ a, count P a = count Q a) :
    ∃ U : I → J → Set α, (∀ i, (⋃ j, U i j) = P i) ∧ (∀ j, (⋃ i, U i j) = Q j) ∧
      (∀ i j k, j ≠ k → Disjoint (U i j) (U i k)) ∧
      (∀ j i k, i ≠ k → Disjoint (U i j) (U k j)) := by
  let m (a : α) : {i // a ∈ P i} ≃ {j // a ∈ Q j} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, card_filter, card_filter]
      exact h a)
  refine ⟨fun i j => {a | ∃ hi : a ∈ P i, (m a ⟨i,hi⟩).val = j}, ?_, ?_, ?_, ?_⟩
  · intro i
    ext a
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨fun ⟨_,hi,_⟩ => hi, fun hi => ⟨_,hi,rfl⟩⟩
  · intro j
    ext a
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (m a ⟨i,hi⟩).property
    · intro hj
      exact ⟨_, ((m a).symm ⟨j,hj⟩).property,
        congrArg Subtype.val ((m a).apply_symm_apply ⟨j,hj⟩)⟩
  · intro i j k hjk
    apply Set.disjoint_left.mpr
    rintro a ⟨hi,hj⟩ ⟨_,hk⟩
    exact hjk (hj.symm.trans hk)
  · intro j i k hik
    apply Set.disjoint_left.mpr
    rintro a ⟨hi,hj⟩ ⟨hk,hl⟩
    exact hik (congrArg Subtype.val ((m a).injective (Subtype.ext (hj.trans hl.symm))))

theorem port_cost [Fintype I] [Fintype J] (d : Almost f e) (P : I → Set α) (Q : J → Set α)
    (h : ∀ a, count P a = count Q a) :
    |(∑ i, f (P i)) - ∑ j, f (Q j)| ≤
      (Fintype.card I * ((Fintype.card J - 1 : ℕ) : ℝ) +
       Fintype.card J * ((Fintype.card I - 1 : ℕ) : ℝ)) * e := by
  obtain ⟨U,hp,hq,hr,hc⟩ := match_ports P Q h
  have step {L M : Type u} [Fintype L] [Fintype M] (V : L → M → Set α)
      (R : L → Set α) (he : ∀ i, (⋃ j, V i j) = R i)
      (hd : ∀ i j k, j ≠ k → Disjoint (V i j) (V i k)) :
      |(∑ i, f (R i)) - ∑ i, ∑ j, f (V i j)| ≤
        Fintype.card L * (((Fintype.card M - 1 : ℕ) : ℝ) * e) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have b := sum_le_sum (s := univ) fun i _ => split_cost d (V i) (hd i) univ
    simpa [he] using b
  have a := step U P hp hr
  have b := step (fun j i => U i j) Q hq hc
  rw [sum_comm (f := fun j i => f (U i j))] at b
  rw [add_mul, mul_assoc, mul_assoc]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp b).2],
    by linarith [(abs_le.mp a).2,(abs_le.mp b).1]⟩

def mark (S : Set α) : ℝ := if S = ∅ then 0 else 1

theorem vertex (d : Almost f e) (S : Set α) (P : Fin 3 → Set α) (Q : Fin 4 → Set α)
    (h : ∀ a, (if a ∈ S then 1 else 0) + count P a = count Q a) :
    |f S + (∑ i, f (P i)) - ∑ j, f (Q j)| ≤ (17 + 7 * mark S) * e := by
  by_cases hs : S = ∅
  · subst S
    have b := port_cost d P Q (by simpa using h)
    norm_num [d.zero,mark] at b ⊢
    exact b
  · let T : Option (Fin 3) → Set α := fun i => i.elim S P
    have b := port_cost d T Q (by intro a; unfold count; rw [Fintype.sum_option]; exact h a)
    norm_num [T,Fintype.sum_option,mark,hs] at b ⊢
    exact b

variable {n : ℕ}

theorem side (d : Almost f e) (S : Fin n → Set α)
    (P : Fin 3 → Fin n → Set α) (Q : Fin 4 → Fin n → Set α)
    (p : Fin 3 → Equiv.Perm (Fin n)) (q : Fin 4 → Equiv.Perm (Fin n))
    (h : ∀ i a, (if a ∈ S i then 1 else 0) + count (fun k => P k (p k i)) a =
      count (fun k => Q k (q k i)) a) :
    |(∑ i, f (S i)) + (∑ k, ∑ i, f (P k i)) - ∑ k, ∑ i, f (Q k i)| ≤
      (17 * n + 7 * ∑ i, mark (S i)) * e := by
  have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    fun i _ => vertex d (S i) _ _ (h i))
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ) 17,
    sum_comm (f := fun i k => f (P k (p k i))),
    sum_comm (f := fun i k => f (Q k (q k i)))] at b
  have perm {L : Type} (R : L → Fin n → Set α) (r : L → Equiv.Perm (Fin n)) (k : L) :
      ∑ i, f (R k (r k i)) = ∑ i, f (R k i) := Equiv.sum_comp (r k) (fun i => f (R k i))
  simpa only [perm P p, perm Q q] using b

theorem routed (G : RegularGraph.Routing n) (d : Almost f e)
    (S T : Fin n → Set α) (h : ∀ a, count S a = count T a) :
    |(∑ i, f (S i)) - ∑ i, f (T i)| ≤
      (34 * n + 7 * ((∑ i, mark (S i)) + ∑ i, mark (T i))) * e := by
  choose x y hx hy hl hr using fun a => G.route
    (fun i => if a ∈ S i then 1 else 0) (fun i => if a ∈ T i then 1 else 0)
    (by intro i; dsimp; split <;> simp) (by intro i; dsimp; split <;> simp) (h a)
  let X := fun k i => {a | x a k i = 1}
  let Y := fun k i => {a | y a k i = 1}
  have cx (a : α) (i : Fin 4 → Fin n) :
      count (fun k => X k (i k)) a = ∑ k, x a k (i k) := by
    apply sum_congr rfl
    intro k _
    split
    · exact (show x a k (i k) = 1 from ‹a ∈ X k (i k)›).symm
    · have hn : x a k (i k) ≠ 1 := ‹a ∉ X k (i k)›
      have := hx a k (i k)
      omega
  have cy (a : α) (i : Fin 3 → Fin n) :
      count (fun k => Y k (i k)) a = ∑ k, y a k (i k) := by
    apply sum_congr rfl
    intro k _
    split
    · exact (show y a k (i k) = 1 from ‹a ∈ Y k (i k)›).symm
    · have hn : y a k (i k) ≠ 1 := ‹a ∉ Y k (i k)›
      have := hy a k (i k)
      omega
  have l := side d S Y X (fun k => (G.rev k).symm) (fun _ => Equiv.refl _) (by
    intro i a
    rw [cy,cx]
    exact hl a i)
  have r := side d T Y X (fun _ => Equiv.refl _) (fun k => (G.fwd k).symm) (by
    intro i a
    rw [cy,cx]
    exact hr a i)
  rw [abs_le] at l r ⊢
  constructor <;> linarith

theorem fill [Fintype I] (P : I → Set α) (k : ℕ) (hk : k * Fintype.card I ≤ n) :
    ∃ S : Fin n → Set α, (∀ a, count S a = k * count P a) ∧
      (∀ g : Set α → ℝ, g ∅ = 0 → ∑ i, g (S i) = k * ∑ i, g (P i)) := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k × I) (β := Fin n) (by simpa)
  let S := Function.extend j (fun x => P x.2) (fun _ => ∅)
  have total {M : Type} [AddCommMonoid M] (g : Set α → M) (hg : g ∅ = 0) :
      ∑ i, g (S i) = k • ∑ i, g (P i) := by
    rw [← sum_subset (subset_univ (univ.image j)) (by
      intro i _ hi
      have h : ¬∃ a, j a = i := by simpa using hi
      simp [S,Function.extend,h,hg]), sum_image j.injective.injOn]
    simp [S,j.injective.extend_apply,Fintype.sum_prod_type]
  refine ⟨S, fun a => ?_, fun g hg => ?_⟩
  · simpa only [count,smul_eq_mul] using total (fun t => if a ∈ t then (1 : ℕ) else 0) (by simp)
  · simpa only [nsmul_eq_mul] using total g hg

def Family : Prop := ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Nonempty (RegularGraph.Routing n)

theorem integer_budget [Fintype I] [Fintype J] (G : Family) (d : Almost f e)
    (P : I → Set α) (Q : J → Set α) (h : ∀ a, count P a = count Q a)
    (m : ℕ) (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ m) :
    |(∑ i, f (P i)) - ∑ j, f (Q j)| ≤
      (34*m+7*(Fintype.card I + (Fintype.card J : ℝ)))*e := by
  by_cases hm : m = 0
  · subst m
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hj)
    simp
  have mp := Nat.pos_of_ne_zero hm
  by_contra! fail
  have gap := sub_pos.mpr fail
  obtain ⟨N,hN⟩ := exists_nat_gt (34*m*e / (|(∑ i, f (P i)) - ∑ j, f (Q j)| -
    (34*m+7*(Fintype.card I + (Fintype.card J : ℝ)))*e) : ℝ)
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
  rw [hs' f d.zero, ht' f d.zero, ← mul_sub, abs_mul, Nat.abs_cast, hs' mark z, ht' mark z,
    ← mul_add] at b
  have bound {L : Type u} [Fintype L] (U : L → Set α) :
      ∑ i, mark (U i) ≤ (Fintype.card L : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ =>
      show mark (U i) ≤ (1 : ℝ) by unfold mark; split <;> norm_num)
  have hn' : (n : ℝ) ≤ k * (m : ℝ) + m := by exact_mod_cast kn
  have hb := mul_le_mul_of_nonneg_left (add_le_add (bound P) (bound Q))
    (Nat.cast_nonneg (α := ℝ) k)
  have hs := (div_lt_iff₀ gap).mp (hN.trans_le (Nat.cast_le.mpr kp))
  linarith only [b,hs,mul_le_mul_of_nonneg_right hn' d.pos,mul_le_mul_of_nonneg_right hb d.pos]

theorem balanced_lists [Fintype I] [Fintype J] (G : Family) (d : Almost f e)
    (P : I → Set α) (Q : J → Set α) (h : ∀ a, count P a = count Q a)
    (same : Fintype.card J = Fintype.card I) :
    |(∑ i, f (P i)) - ∑ j, f (Q j)| ≤ 24*e*(Fintype.card I+(Fintype.card J : ℝ)) := by
  have k := integer_budget G d P Q h _ le_rfl same.le
  rw [same] at k ⊢
  linarith only [k]

theorem integer_lists [Fintype I] [Fintype J] (G : Family) (d : Almost f e)
    (P : I → Set α) (Q : J → Set α) (h : ∀ a, count P a = count Q a) :
    |(∑ i, f (P i)) - ∑ j, f (Q j)| ≤
      41 * e * (Fintype.card I + (Fintype.card J : ℝ)) := by
  have k := integer_budget G d P Q h (Fintype.card I+Fintype.card J)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  rw [Nat.cast_add] at k
  linarith only [k]

theorem repeated [Fintype I] (G : Family) (d : Almost f e)
    (P : I → Set α) (u v : I → ℕ)
    (h : ∀ a, (∑ i, if a ∈ P i then u i else 0) = ∑ i, if a ∈ P i then v i else 0) :
    |(∑ i, (u i : ℝ) * f (P i)) - ∑ i, (v i : ℝ) * f (P i)| ≤
      41 * e * ((∑ i, (u i : ℝ)) + ∑ i, (v i : ℝ)) := by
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
    |∑ i, (z i : ℝ) * f (P i)| ≤ 41 * e * ∑ i, |(z i : ℝ)| := by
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

end EMG.Boolean
