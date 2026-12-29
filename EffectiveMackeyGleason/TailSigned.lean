import EffectiveMackeyGleason.TailBinary
import EffectiveMackeyGleason.TailTree

noncomputable section
namespace EMG.Tail
open FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ} {m : ℕ}

/-- Balanced comparison with the complementary projection in a fixed plane. -/
def Signed (S : Spectrum X) (g : X → ℝ) (ε : ℝ) (L : X →L[ℝ] ℝ) (E p : X) :=
  S.proj p ∧ S.proj (E-p) ∧ S.orth p (E-p) ∧
    |(g p-g (E-p))/2-L (p-(E-p))| ≤ 18*ε

theorem signed (d : Data S g B ε) {E p : X} {L : X →L[ℝ] ℝ}
    (h : Signed S g ε L E p) :
    |g p-(g E/2-L E)-2*L p| ≤ (37/2)*ε := by
  have i := d.add _ _ h.1 h.2.1 h.2.2.1
  unfold defect at i
  rw [add_sub_cancel,abs_le] at i
  have j := abs_le.mp h.2.2.2
  rw [map_sub,map_sub] at j
  rw [abs_le]
  constructor <;> linarith only [i,j]

theorem signed_binary (d : Data S g B ε) {p : Orbit X} (a : BinaryPath S p)
    {E x : X} {L : X →L[ℝ] ℝ}
    (h : ∀ j, Signed S g ε L E (a.bit j))
    (expansion : HasSum (fun j => weight j • a.bit j) x) :
    |mean g p-(g E/2-L E)-2*L x| ≤ (139/2)*ε := by
  let w := binaryScore g a
  let c := g E/2-L E
  have total : HasSum (fun j => weight j *
      (2*w j-w (j+1)-c-2*L (a.bit j))) (w 0-c-2*L x) := by
    have t := ((telescope w (binaryScore_bound d a)).sub (weight_sum.mul_right c)).sub
      ((expansion.map L L.continuous).mul_left 2)
    rw [one_mul] at t
    convert t using 1
    funext j
    simp only [Function.comp_apply,map_smul,smul_eq_mul]
    ring
  have v := total.norm_le_of_bounded (weight_sum.mul_right ((121/2)*ε)) (by
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg j)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
    have i := abs_le.mp (signed d (h j))
    have s := abs_le.mp (binaryScore_step d a j)
    unfold w c
    rw [abs_le]
    constructor <;> linarith only [i,s])
  rw [Real.norm_eq_abs,one_mul,abs_le] at v
  unfold w c at v
  have u := abs_le.mp (binaryStart d a)
  rw [abs_le]
  constructor <;> linarith only [u,v]

def Disjoint (S : Spectrum X) (f : Fin m → X) :=
  (∀ i, S.proj (f i)) ∧ ∀ i (s : Finset (Fin m)), i ∉ s → S.orth (f i) (∑ j ∈ s, f j)

theorem disjoint_sum (d : Data S g B ε) {f : Fin m → X} (h : Disjoint S f) :
    |∑ i, g (f i)| ≤ B+m*ε := by
  have aux (s : Finset (Fin m)) : S.proj (∑ j ∈ s, f j) ∧
      |g (∑ j ∈ s, f j)-∑ j ∈ s, g (f j)| ≤ s.card*ε := by
    induction s using Finset.induction_on with
    | empty => simp [S.zero,d.zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_not_mem hi]
      have o := h.2 i s hi
      refine ⟨S.sum_proj (h.1 i) ih.1 o,?_⟩
      have a := abs_le.mp (d.add _ _ (h.1 i) ih.1 o)
      unfold defect at a
      have b := abs_le.mp ih.2
      push_cast
      rw [abs_le]
      constructor <;> linarith only [a,b]
  obtain ⟨u,v⟩ := aux Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,abs_le] at v
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (d.bound _ u)]

/-- The reversed second coordinate is retained. The first-coordinate
difference slices are disjoint, so their signed sum costs only one merge. -/
structure Mesh (S : Spectrum X) (f h : Fin m → X) where
  left : Fin m → X
  right : Fin m → X
  edge : Fin m → X
  rev : Equiv.Perm (Fin m)
  disjoint : Disjoint S edge
  split : ∀ i, S.proj (left i) ∧ S.proj (right i) ∧ S.orth (left i) (right i) ∧
    f i = left i + right i
  grow : ∀ i, S.orth (left i) (edge i)
  join : ∀ i, S.orth (left i+edge i) (right (rev i)) ∧ h i = left i+edge i+right (rev i)

theorem mesh_sum (d : Data S g B ε) {f h : Fin m → X} (a : Mesh S f h) :
    |(∑ i, g (f i))-∑ i, g (h i)| ≤ 4*m*ε+B := by
  have aux (i) :
      |g (f i)-g (h i)+g (a.edge i)-g (a.right i)+g (a.right (a.rev i))| ≤ 3*ε := by
    obtain ⟨l,r,o,e⟩ := a.split i
    have u := abs_le.mp (d.add _ _ l r o)
    have v := abs_le.mp (d.add _ _ l (a.disjoint.1 i) (a.grow i))
    have w := abs_le.mp (d.add _ _ (S.sum_proj l (a.disjoint.1 i) (a.grow i))
      (a.split (a.rev i)).2.1 (a.join i).1)
    unfold defect at u v w
    rw [e,(a.join i).2,abs_le]
    constructor <;> linarith only [u,v,w]
  have t := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => aux i))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp a.rev (fun i => g (a.right i)),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,abs_le] at t
  have u := abs_le.mp (disjoint_sum d a.disjoint)
  rw [abs_le]
  constructor <;> linarith only [u,t]

end EMG.Tail
