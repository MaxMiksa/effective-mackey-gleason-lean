import EffectiveMackeyGleason.Spectral
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

noncomputable section
namespace EMG.ConvexRows

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

/-- A change of orthogonal coordinates, with a remainder invisible to the row. -/
structure Exchange (S : Spectrum X) (N : X → Prop) (p : X) {k : ℕ}
    (q : Fin k → X) : Prop where
  parent : S.proj p
  children : ∀ i, S.proj (q i)
  disjoint : ∀ i (t : Finset (Fin k)), i ∉ t → S.orth (q i) (∑ j ∈ t, q j)
  total : ∃ r, S.proj r ∧ N r ∧ S.orth p r ∧ p+r = ∑ i, q i

def Cancel (S : Spectrum X) (N : X → Prop) (p q : X) : Prop :=
  S.proj p ∧ S.proj q ∧ S.orth p q ∧
    ∃ a b, S.proj a ∧ S.proj b ∧ S.orth a b ∧ N a ∧ N b ∧ p+q = a+b

/-- Geometric witnesses only. The index of a column is the square of its
normalization denominator. The common cancelling column need not be admissible. -/
structure Chart (S : Spectrum X) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  null : X → Prop
  col : ℕ → Y → X → Prop
  proj : ∀ {k x p}, col k x p → S.proj p
  exists_col : ∀ x, ‖x‖ ≤ 1 → ∃ p, col 1 x p
  zero : ∀ {k p}, col k 0 p → null p
  flip : X → X
  neg : ∀ {x p}, col 1 x p → col 1 (-x) (flip p)
  common : ∀ {k x p q}, col k x p → col k x q →
    ∃ r, Cancel S null p r ∧ Cancel S null q r
  repeat_col : ∀ {k : ℕ}, k = 2 ∨ k = 3 → ∀ {x p}, col k x p →
    ∃ a q, col 1 x a ∧ Exchange S null a (q : Fin k → X) ∧
      (∃ i, q i = p) ∧ ∀ i, col k x (q i)
  rotate : ∀ {k : ℕ}, k = 2 ∨ k = 3 → ∀ (x : Fin k → Y), (∀ i, ‖x i‖ ≤ 1) →
    ∀ p, col 1 ((k:ℝ)⁻¹ • ∑ i, x i) p →
      ∃ q, Exchange S null p (q : Fin k → X) ∧ ∀ i, col k (x i) (q i)

structure Values (C : Chart S Y) (g : X → ℝ) (B ε : ℝ) : Prop where
  data : Data S g B ε
  zero : ∀ p, S.proj p → C.null p → g p = 0
  neg : ∀ p, S.proj p → g (C.flip p) = -g p

variable {C : Chart S Y} {p q : X} {x : Y} {k : ℕ}

theorem cancellation (d : Values C g B ε) (h : Cancel S C.null p q) :
    |g p + g q| ≤ 2*ε := by
  obtain ⟨hp,hq,o,a,b,ha,hb,u,v,w,e⟩ := h
  have l := d.data.add p q hp hq o
  have r := d.data.add a b ha hb u
  unfold defect at l r
  rw [e] at l
  rw [d.zero a ha v,d.zero b hb w] at r
  rw [abs_le] at l r ⊢
  constructor <;> linarith

theorem diameter (d : Values C g B ε) (a : C.col k x p) (b : C.col k x q) :
    |g p-g q| ≤ 4*ε := by
  obtain ⟨r,u,v⟩ := C.common a b
  have l := abs_le.mp (cancellation d u)
  have t := abs_le.mp (cancellation d v)
  rw [abs_le]
  constructor <;> linarith

theorem exchange (d : Values C g B ε) {f : Fin k → X} (hk : 0 < k)
    (h : Exchange S C.null p f) : |g p - ∑ i, g (f i)| ≤ k*ε := by
  have aux (t : Finset (Fin k)) :
      S.proj (∑ i ∈ t, f i) ∧ (t.Nonempty →
      |g (∑ i ∈ t, f i) - ∑ i ∈ t, g (f i)| ≤ (t.card-1:ℝ)*ε) := by
    induction t using Finset.induction_on with
    | empty => simp [S.zero]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_not_mem hi]
      refine ⟨S.sum_proj (h.children i) ih.1 (h.disjoint i t hi),fun _ => ?_⟩
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simp
      have a := d.data.add _ _ (h.children i) ih.1 (h.disjoint i t hi)
      unfold defect at a
      have b := abs_le.mp (ih.2 ht)
      push_cast
      rw [abs_le] at a ⊢
      constructor <;> linarith
  letI : NeZero k := ⟨hk.ne'⟩
  have t := (aux Finset.univ).2 Finset.univ_nonempty
  rw [Finset.card_univ,Fintype.card_fin] at t
  obtain ⟨r,hr,z,o,e⟩ := h.total
  have a := d.data.add p r h.parent hr o
  unfold defect at a
  rw [e,d.zero r hr z] at a
  rw [abs_le] at a t ⊢
  constructor <;> linarith

theorem rescale (d : Values C g B ε) (hk : k = 2 ∨ k = 3) (a : C.col k x p) :
    ∃ r, C.col 1 x r ∧ |k*g p-g r| ≤ (5*k-4)*ε := by
  obtain ⟨r,f,hr,h,⟨i,hi⟩,hf⟩ := C.repeat_col hk a
  refine ⟨r,hr,?_⟩
  have u := exchange d (by omega) h
  have b := (Finset.abs_sum_le_sum_abs (fun j => g p-g (f j)) Finset.univ).trans
    (Finset.sum_le_sum (g := fun j => if j = i then 0 else 4*ε) (by
      intro j _
      dsimp only
      split
      · subst j; simp [hi]
      · exact diameter d a (hf j)))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at b
  have e : (∑ j : Fin k, if j = i then 0 else 4*ε) = (k:ℝ)*(4*ε)-4*ε := by
    simp_rw [show ∀ j : Fin k, (if j = i then 0 else 4*ε) =
        4*ε - (if j = i then 4*ε else 0) from fun j => by split <;> simp]
    simp [Finset.sum_sub_distrib]
  rw [e,abs_le] at b
  rw [abs_le] at u ⊢
  constructor <;> linarith

theorem descend (d : Values C g B ε) (hk : k = 2 ∨ k = 3) (f : Fin k → Y)
    (hf : ∀ i, ‖f i‖ ≤ 1) (a : C.col 1 ((k:ℝ)⁻¹ • ∑ i, f i) p) :
    ∃ r : Fin k → X, (∀ i, C.col 1 (f i) (r i)) ∧
      |g p - (∑ i, g (r i))/k| ≤ (6*k-4)*ε := by
  obtain ⟨q,h,hq⟩ := C.rotate hk f hf p a
  choose r hr b using fun i => rescale d hk (hq i)
  refine ⟨r,hr,?_⟩
  have u := exchange d (by omega) h
  have t := (Finset.abs_sum_le_sum_abs (fun i => k*g (q i)-g (r i)) Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => b i))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at t
  rw [abs_le] at u t ⊢
  rcases hk with rfl | rfl <;> norm_num at u t ⊢ <;> constructor <;> linarith

theorem halve (d : Values C g B ε) (hx : ‖x‖ ≤ 1)
    (a : C.col 1 ((2:ℝ)⁻¹ • x) p) :
    ∃ r, C.col 1 x r ∧ |2*g p-g r| ≤ 10*ε := by
  have hf : ∀ i, ‖(![x,(0:Y)] : Fin 2 → Y) i‖ ≤ 1 := by
    intro i
    fin_cases i <;> simp [hx]
  obtain ⟨q,h,hq⟩ := C.rotate (k:=2) (.inl rfl) ![x,0] hf p
    (by simpa [Fin.sum_univ_two] using a)
  obtain ⟨r,hr,b⟩ := rescale d (.inl rfl) (hq 0)
  refine ⟨r,hr,?_⟩
  have u := exchange d (by decide) h
  have z : C.col 2 0 (q 1) := hq 1
  rw [Fin.sum_univ_two,d.zero _ (C.proj z) (C.zero z)] at u
  norm_num [abs_le] at b u ⊢
  constructor <;> linarith

end EMG.ConvexRows
