import EffectiveMackeyGleason.AlbertLayers
import EffectiveMackeyGleason.Exceptional
import Mathlib.Tactic.Module

/-! Real diagonal and cyclic octonionic coordinates with the product norm. -/

noncomputable section
namespace EMG.Jordan.Albert

abbrev FieldSpace (Y O : Type*) [TopologicalSpace Y] [TopologicalSpace O] :=
  (Fin 3 → C(Y,ℝ)) × (Fin 3 → C(Y,O))

variable {Y O : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup O] [NormedSpace ℝ O]

abbrev D (Y : Type*) [TopologicalSpace Y] := Fin 3 → C(Y,ℝ)

def diagonal : FieldSpace Y O →L[ℝ] FieldSpace Y O :=
  (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

def entry (i : Fin 3) : FieldSpace Y O →L[ℝ] C(Y,O) :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

def slot (i : Fin 3) : C(Y,O) →L[ℝ] FieldSpace Y O :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => C(Y,O)) i)

theorem slot_apply (i j : Fin 3) (x : C(Y,O)) :
    (slot i x).2 j = if j = i then x else 0 := by
  change (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => C(Y,O)) i x) j = _
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem decompose (p : FieldSpace Y O) :
    p = diagonal p + ∑ i, slot i (entry i p) := by
  rw [Fin.sum_univ_three]
  apply Prod.ext
  · change p.1 = p.1 + (0 + 0 + 0)
    simp
  · funext i
    simp only [Prod.snd_add,Pi.add_apply,slot_apply]
    change p.2 i = 0 + _
    fin_cases i <;> simp [entry]

def bits : Set (FieldSpace Y O) :=
  {p | p.2 = 0 ∧ ∀ i t, p.1 i t = 0 ∨ p.1 i t = 1}

def binary (x : C(Y,O)) : Prop := ∀ t, ‖x t‖ = 0 ∨ ‖x t‖ = 1

def corner (i : Fin 3) (x : C(Y,O)) : FieldSpace Y O :=
  ((fun k => if k = i then 0 else ⟨fun t => ‖x t‖ / 2, x.continuous.norm.div_const 2⟩),
    (slot i ((1/2 : ℝ) • x)).2)

theorem corner_sub (i : Fin 3) (x : C(Y,O)) : corner i x - corner i (-x) = slot i x := by
  apply Prod.ext
  · change (corner i x).1 - (corner i (-x)).1 = 0
    apply sub_eq_zero.mpr
    funext k
    ext t
    by_cases e : k = i <;> simp [corner,e]
  · change (slot i ((1/2 : ℝ) • x)).2 - (slot i ((1/2 : ℝ) • -x)).2 = _
    rw [← Prod.snd_sub,← map_sub,smul_neg,sub_neg_eq_add,← add_smul]
    norm_num

def ray (i : Fin 3) (x : C(Y,O)) : Set (FieldSpace Y O) :=
  {p | ∃ u : C(Y,O), binary u ∧ (∀ t, ∃ a : ℝ, u t = a • x t) ∧ p = corner i u}

variable [MulOneClass O] [StarMul O]

def projections : Set (FieldSpace Y O) :=
  {p | ∀ t, ProjectionRows (p.1 0 t) (p.1 1 t) (p.1 2 t)
    (p.2 0 t) (p.2 1 t) (p.2 2 t)}

def matrix (p : FieldSpace Y O) (t : Y) : Matrix (Fin 3) (Fin 3) O :=
  !![p.1 0 t • (1:O), p.2 2 t, star (p.2 1 t);
     star (p.2 2 t), p.1 1 t • (1:O), p.2 0 t;
     p.2 1 t, star (p.2 0 t), p.1 2 t • (1:O)]

theorem half [CompactSpace Y] {p : FieldSpace Y O} (hp : p ∈ projections) (i : Fin 3) :
    ‖entry i p‖ ≤ 1/2 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro t
  change ‖p.2 i t‖ ≤ _
  fin_cases i
  · exact (hp t).half.1
  · exact (hp t).half.2.1
  · exact (hp t).half.2.2

theorem positiveDiag {p : FieldSpace Y O} (hp : p ∈ projections) (i : Fin 3) (t : Y) :
    p.1 i t ∈ Set.Icc (0:ℝ) 1 := by
  have aux {a b c : ℝ} (h : a^2+b^2+c^2 = a) : a ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg b,sq_nonneg c]
  fin_cases i
  · exact aux (hp t).rowA
  · exact aux (hp t).rowB
  · exact aux (hp t).rowC

variable [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

omit [StarModule ℝ O] in
theorem ofMatrix (A : Composition O) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {p : FieldSpace Y O} (h : ∀ t, (matrix p t).IsHermitian)
    (sq : ∀ t, matrix p t * matrix p t = matrix p t) : p ∈ projections :=
  fun t => projectionRowsOfMatrix A ns (h t) (sq t) rfl rfl rfl

omit [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem hermitian (p : FieldSpace Y O) (t : Y) : (matrix p t).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matrix,star_smul]

omit [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem zeroProducts (A : Composition O) (x : O) : x * 0 = 0 ∧ 0 * x = 0 := by
  exact ⟨by simpa using A.rightSub x 0 0,by simpa using A.leftSub 0 0 x⟩

omit [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem bits_subset (A : Composition O) : bits (Y := Y) ⊆ projections (O := O) := by
  rintro p ⟨h,b⟩ t
  have e (i : Fin 3) : (p.1 i t)^2 = p.1 i t := by
    rcases b i t with he | he <;> simp [he]
  have sz : star (0:O) = 0 := by simpa using A.conjugate 0
  constructor <;> simp [h,e,sz,(zeroProducts A 0).1]

omit [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem corner_mem (A : Composition O) (i : Fin 3) {x : C(Y,O)} (hx : binary x) :
    corner i x ∈ projections := by
  intro t
  have e : (‖x t‖/2)^2 + (‖x t‖/2)^2 = ‖x t‖/2 := by
    rcases hx t with h | h <;> norm_num [h]
  have l (u : O) := (zeroProducts A u).1
  have r (u : O) := (zeroProducts A u).2
  have m : ‖(1/2 : ℝ) • x t‖ = ‖x t‖/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    ring
  have z : (1 - ‖x t‖/2 - ‖x t‖/2) • ((1/2 : ℝ) • x t) = 0 := by
    rcases hx t with h | h
    · simp [norm_eq_zero.mp h]
    · norm_num [h]
  have sz : star (0:O) = 0 := by simpa using A.conjugate 0
  simp only [one_div] at m z
  fin_cases i <;> constructor <;> simp [corner,slot_apply,m,e,z,l,r,sz]

end EMG.Jordan.Albert
