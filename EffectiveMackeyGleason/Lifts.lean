import EffectiveMackeyGleason.Charges

noncomputable section
namespace EMG.RegularGraph
open Finset

variable {n : ℕ}
def Upper (w : Fin n → Fin n → ℕ) :=
  ∀ u v : Fin n → ℝ, (∑ i, u i) + (∑ j, v j) = 0 →
    2 * (∑ i, ∑ j, (w i j : ℝ) * u i * v j) ≤
      2 * Real.sqrt 6 * ((∑ i, u i ^ 2) + ∑ j, v j ^ 2)

def GoodSigns (w : Fin n → Fin n → ℕ) (s : Fin n → Fin n → Bool) :=
  ∀ u v : Fin n → ℝ,
    2 * (∑ i, ∑ j, (if s i j then (w i j : ℝ) else -(w i j : ℝ)) * u i * v j) ≤
      2 * Real.sqrt 6 * ((∑ i, u i ^ 2) + ∑ j, v j ^ 2)

/-- The signing theorem only for simple bipartite graphs of degree seven. -/
def Interlacing : Prop := ∀ {n : ℕ} (w : Fin n → Fin n → ℕ),
  Regular w 7 → (∀ i j, w i j ≤ 1) → ∃ s, GoodSigns w s

def idx (i : Fin n) (k : Fin 2) : Fin (n*2) := finProdFinEquiv (i,k)

theorem expand_sum {R : Type*} [AddCommMonoid R] (f : Fin (n*2) → R) :
    ∑ i, f i = ∑ i, (f (idx i 0) + f (idx i 1)) := by
  rw [← (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).sum_comp f,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,idx]

def doubleCover (w : Fin n → Fin n → ℕ) (s : Fin n → Fin n → Bool)
    (a b : Fin (n*2)) : ℕ :=
  let x : Fin n × Fin 2 := finProdFinEquiv.symm a
  let y : Fin n × Fin 2 := finProdFinEquiv.symm b
  if s x.1 y.1 = decide (x.2 = y.2) then w x.1 y.1 else 0

variable {w : Fin n → Fin n → ℕ} {s : Fin n → Fin n → Bool}
theorem double_entry (i j : Fin n) (a b : Fin 2) :
    doubleCover w s (idx i a) (idx j b) =
    if s i j = decide (a = b) then w i j else 0 := by
  simp [doubleCover,idx]

theorem double_simple (h : ∀ i j, w i j ≤ 1) : ∀ i j, doubleCover w s i j ≤ 1 := by
  intro i j
  unfold doubleCover
  dsimp only
  split
  · apply h
  · exact Nat.zero_le _

theorem double_regular (h : Regular w 7) : Regular (doubleCover w s) 7 := by
  constructor
  · intro x
    obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).surjective x
    rw [expand_sum,← h.1 i]
    apply sum_congr rfl
    intro j _
    change doubleCover w s (idx i a) _ + doubleCover w s (idx i a) _ = _
    fin_cases a <;> cases e : s i j <;> simp [double_entry,e]
  · intro x
    obtain ⟨⟨j,b⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).surjective x
    rw [expand_sum,← h.2 j]
    apply sum_congr rfl
    intro i _
    change doubleCover w s _ (idx j b) + doubleCover w s _ (idx j b) = _
    fin_cases b <;> cases e : s i j <;> simp [double_entry,e]

def evenPart (u : Fin (n*2) → ℝ) (i : Fin n) := u (idx i 0) + u (idx i 1)
def oddPart (u : Fin (n*2) → ℝ) (i : Fin n) := u (idx i 0) - u (idx i 1)

theorem energy_pair (u : Fin (n*2) → ℝ) :
    (∑ i, evenPart u i ^ 2) + (∑ i, oddPart u i ^ 2) = 2 * ∑ i, u i ^ 2 := by
  rw [← sum_add_distrib, expand_sum (fun i => u i ^ 2), mul_sum]
  apply sum_congr rfl
  intro i _
  unfold evenPart oddPart
  ring

theorem adjacency_pair (u v : Fin (n*2) → ℝ) :
    2 * (∑ i, ∑ j, (doubleCover w s i j : ℝ) * u i * v j) =
    (∑ i, ∑ j, (w i j : ℝ) * evenPart u i * evenPart v j) +
    ∑ i, ∑ j, (if s i j then (w i j : ℝ) else -(w i j : ℝ)) * oddPart u i * oddPart v j := by
  rw [expand_sum, mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,expand_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases e : s i j <;> simp [evenPart,oddPart,double_entry,e] <;> ring

theorem double_upper (hw : Upper w) (hs : GoodSigns w s) : Upper (doubleCover w s) := by
  intro u v h
  rw [expand_sum,expand_sum v] at h
  rw [adjacency_pair]
  have a := congrArg (fun t => Real.sqrt 6 * t) (energy_pair u)
  have b := congrArg (fun t => Real.sqrt 6 * t) (energy_pair v)
  dsimp only at a b
  linarith only [a,b,hw (evenPart u) (evenPart v) h, hs (oddPart u) (oddPart v)]

theorem complete_upper : Upper (fun _ _ : Fin 7 => 1) := by
  intro u v h
  simp only [Nat.cast_one,one_mul,← mul_sum,← sum_mul]
  have nonneg : 0 ≤ 2 * Real.sqrt 6 * ((∑ i, u i ^ 2) + ∑ i, v i ^ 2) := by positivity
  rw [eq_neg_of_add_eq_zero_left h]
  nlinarith only [nonneg,sq_nonneg (∑ i, v i)]

theorem construct (g : Interlacing) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ w : Fin n → Fin n → ℕ, Regular w 7 ∧ (∀ i j, w i j ≤ 1) ∧ Upper w := by
  induction N with
  | zero => exact ⟨7,by decide,fun _ _ => 1,by simp [Regular],fun _ _ => le_rfl,complete_upper⟩
  | succ N ih =>
    obtain ⟨n,hn,w,r,b,t⟩ := ih
    obtain ⟨s,hs⟩ := g w r b
    exact ⟨n*2,by omega,doubleCover w s,double_regular r,double_simple b,double_upper t hs⟩

theorem family_of_signings (g : Interlacing) : MSS := by
  intro N
  obtain ⟨n,hn,w,r,_,t⟩ := construct g N
  exact ⟨n,hn,w,r,gap_of_adjacency r t⟩

theorem boolean_correction {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D : Spectrum C(X, ℝ)} (g : Interlacing) (d : Charges.ClopenModel D) :
    Fields.BooleanCharge D :=
  Charges.clopen_charge (family_of_signings g) d

end EMG.RegularGraph
