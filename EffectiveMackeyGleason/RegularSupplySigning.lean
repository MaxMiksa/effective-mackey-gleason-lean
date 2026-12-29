import EffectiveMackeyGleason.Lifts
import EffectiveMackeyGleason.NetworkSupply

/-! Signing a simple regular matrix by applying the Rayleigh bound to its support. -/

noncomputable section
namespace EMG.RegularGraph

open Finset

variable {n : ℕ} (w : Fin n → Fin n → ℕ)

abbrev SupportEdge := {e : Fin n × Fin n // w e.1 e.2 = 1}

def supportGraph : Network.Center.Graph (Vertex n) (SupportEdge w) :=
  ⟨fun e => .inl e.val.1, fun e => .inr e.val.2⟩

theorem sum_support {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M) :
    (∑ e : SupportEdge w, f e.val.1 e.val.2) =
      ∑ i, ∑ j, if w i j = 1 then f i j else 0 := by
  let S := univ.filter fun e : Fin n × Fin n => w e.1 e.2 = 1
  rw [← sum_subtype S (p := fun e => w e.1 e.2 = 1) (by simp [S])
    (fun e => f e.1 e.2)]
  unfold S
  rw [sum_filter,Fintype.sum_prod_type]

theorem support_degree {d : ℕ} (reg : Regular w d) (simple : ∀ i j, w i j ≤ 1)
    (v : Vertex n) :
    (univ.filter fun e => (supportGraph w).src e = v ∨ (supportGraph w).dst e = v).card = d := by
  have entry (i j) : (if w i j = 1 then 1 else 0) = w i j := by
    have := simple i j
    split <;> omega
  rw [card_eq_sum_ones,sum_filter]
  cases v with
  | inl i =>
    simp only [supportGraph,Sum.inl.injEq,Sum.inr_ne_inl,or_false]
    rw [sum_support w (fun x _ => if x = i then 1 else 0),sum_comm]
    have swap (x y) : (if w x y = 1 then (if x = i then 1 else 0) else 0) =
        if x = i then w x y else 0 := by
      by_cases h : x = i <;> simp [h,entry]
    simp only [swap,sum_ite_eq',mem_univ,if_true,reg.1]
  | inr j =>
    simp only [supportGraph,Sum.inr.injEq,Sum.inl_ne_inr,false_or]
    rw [sum_support w (fun _ y => if y = j then 1 else 0)]
    have swap (x y) : (if w x y = 1 then (if y = j then 1 else 0) else 0) =
        if y = j then w x y else 0 := by
      by_cases h : y = j <;> simp [h,entry]
    simp only [swap,sum_ite_eq',mem_univ,if_true,reg.2]

/-- A signing for every simple seven-regular matrix, not just for the
matrices obtained by iterating a particular sequence of double covers. -/
theorem interlacing : Interlacing := by
  intro n w reg simple
  obtain ⟨s,sign,good⟩ := Network.Ramanujan.supply (by decide : 3 ≤ 7)
    (Vertex n) (SupportEdge w) (supportGraph w) (fun _ => Sum.inl_ne_inr)
    (fun v => (support_degree w reg simple v).le)
  let a := fun i j => if h : w i j = 1 then s ⟨(i,j),h⟩ else 0
  let b := fun i j => decide (a i j = 1)
  have value (i j) : (if b i j then (w i j : ℝ) else -(w i j : ℝ)) = a i j := by
    by_cases h : w i j = 1
    · have ha : a i j = s ⟨(i,j),h⟩ := dif_pos h
      rcases sign ⟨(i,j),h⟩ with k | k <;> norm_num [b,ha,k,h]
    · have hz : w i j = 0 := by have := simple i j; omega
      simp [a,hz]
  refine ⟨b,?_⟩
  intro u v
  have ray := good (Sum.elim u v)
  have eq : (∑ e : SupportEdge w, s e * u e.val.1 * v e.val.2) =
      ∑ i, ∑ j, a i j * u i * v j := by
    have atEdge (e : SupportEdge w) : a e.val.1 e.val.2 = s e := dif_pos e.property
    simp_rw [← atEdge]
    rw [sum_support w (fun i j => a i j * u i * v j)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : w i j = 1 <;> simp [a,h]
  simp only [value]
  rw [← eq]
  norm_num [supportGraph,Fintype.sum_sum_type,Real.norm_eq_abs] at ray
  exact ray

end EMG.RegularGraph
