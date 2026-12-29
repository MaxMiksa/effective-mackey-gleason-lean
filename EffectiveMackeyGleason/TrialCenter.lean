import EffectiveMackeyGleason.Phases
import EffectiveMackeyGleason.TableCut
import EffectiveMackeyGleason.CornerPrice

noncomputable section
namespace EMG.Cascade
open Pricing OddFit Finset Final
universe u
variable {I : Type u} {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N : ℕ} {p : I → X} {f : I → ℝ} {b : Route} {ε : ℝ}

/-- The characters test order; only finite linear combinations will
be passed through the positive functional. -/
structure Center (b : Route) (I : Type u) where
  Y : Type u
  Z : Type u
  [ringZ : NormedCommRing Z]
  [algZ : NormedAlgebra ℝ Z]
  ev : Y → Z →ₐ[ℝ] ℝ
  separates : ∀ z z', (∀ y, ev y z = ev y z') → z = z'
  fee : Z →L[ℝ] ℝ
  pos : ∀ z, (∀ y, 0 ≤ ev y z) → 0 ≤ fee z
  r : I → Z
  hr : ∀ i y, ev y (r i) ∈ Set.Icc (0:ℝ) 1
  H : ℕ → I → Z
  evalH : ∀ j i y, ev y (H j i) = shape b j (ev y (r i))

attribute [instance] Center.ringZ Center.algZ
variable (C : Center b I)

def heat (j : ℕ) (i : I) := C.fee (C.H j i)

theorem weight_pos : 0 ≤ C.fee 1 :=
  C.pos 1 (fun _ => by simp)

theorem start (i : I) : heat C 0 i ≤ C.fee 1/2 := by
  have h := C.pos ((1/2:ℝ) • (1:C.Z) - C.H 0 i) (by
    intro y
    simpa only [map_sub,map_smul,map_one,smul_eq_mul,mul_one,C.evalH,sub_nonneg]
      using shape_start b (C.hr i y))
  rw [map_sub,map_smul,smul_eq_mul] at h
  unfold heat
  linarith

theorem finish (i : I) : heat C (depth b) i = 2*C.fee (C.r i*(1-C.r i)) := by
  have h : C.H (depth b) i = (2:ℝ) • (C.r i*(1-C.r i)) := by
    apply C.separates
    intro y
    simp only [C.evalH,shape_end,map_smul,map_mul,map_sub,map_one,smul_eq_mul,mul_assoc]
  simp only [heat,h,map_smul,smul_eq_mul]

variable [Fintype J] {w : J → ℝ} {weight : ℝ}

theorem expected {j : ℕ} (hj : j < depth b) (hm : 0 < m)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (i : I) (v : J → Fin m → I)
    (law : ∀ y, Law b j m w (C.ev y (C.r i))
      (fun a => mean (fun k => C.ev y (C.H (j+1) (v a k))))) :
    ∑ a, w a * mean (heat C (j+1) ∘ v a) ≤
      rate b j * heat C j i + 2*C.fee 1*(1/m) := by
  let z : C.Z := rate b j • C.H j i + (2/(m:ℝ)) • (1:C.Z) -
    ∑ a, w a • ((m:ℝ)⁻¹ • ∑ k, C.H (j+1) (v a k))
  have hz : 0 ≤ C.fee z := by
    apply C.pos
    intro y
    have h := average b hj (C.hr i y) hm hw hs (law y)
    rw [← C.evalH j i y] at h
    simpa only [z,mean,map_sub,map_add,map_smul,map_one,map_sum,smul_eq_mul,
      mul_one,sub_nonneg] using h
  simp only [z,map_sub,map_add,map_smul,map_sum,smul_eq_mul,sub_nonneg] at hz
  simpa only [heat,mean,Function.comp_apply,smul_eq_mul,div_eq_mul_inv,one_mul,
    mul_right_comm (2:ℝ) _ (C.fee 1)] using hz

open Sync in
theorem select (l : List (ℝ × I)) (h g : I → ℝ) (a : ℝ) (v : J → I → Fin m → I)
    (hw : ∀ j, 0 ≤ w j) (sum : ∑ j, w j = 1)
    (cap : ∀ i, (∃ c, (c,i) ∈ l) → ∑ j, w j*mean (g ∘ v j i) ≤ a*h i + 2*weight*(1/m))
    (sm : size l ≤ 1) (hw' : 0 ≤ weight) :
    ∃ j, potential g (replace (fun i => children (v j i)) l) ≤
      a*potential h l + 2*weight*(1/m) := by
  let H := fun j l => potential g (replace (fun i => children (v j i)) l)
  have aux : (∑ j, w j*H j l) ≤ a*potential h l + 2*weight*(1/m)*size l := by
    clear sm
    induction l with
    | nil => simp [H,replace,potential,size]
    | cons x l ih =>
      have step (j) : H j (x::l) = |x.1| * mean (g ∘ v j x.2)+H j l := by
        rw [← children_potential]
        simp [H,replace,potential]
      simp only [step,mul_add,sum_add_distrib]
      rw [show (∑ j, w j*(|x.1| * mean (g ∘ v j x.2))) =
        |x.1| * ∑ j, w j*mean (g ∘ v j x.2) by
          rw [mul_sum];apply sum_congr rfl;intros;ring]
      change _ ≤ a*(|x.1| * h x.2+potential h l)+2*weight*(1/m)*(|x.1|+size l)
      have rest := ih (fun i hi => by
        obtain ⟨c,hc⟩ := hi
        exact cap i ⟨c,List.mem_cons_of_mem _ hc⟩)
      have head := cap x.2 ⟨x.1, List.mem_cons_self⟩
      linarith only [rest,mul_le_mul_of_nonneg_left head (abs_nonneg x.1)]
  have hn : (univ : Finset J).Nonempty := by
    by_contra! k
    rw [Finset.not_nonempty_iff_eq_empty.mp k,sum_empty] at sum
    norm_num at sum
  obtain ⟨j,_,t⟩ := exists_min_image univ (fun j => H j l) hn
  have b := sum_le_sum (s:=univ) (fun i hi => mul_le_mul_of_nonneg_left (t i hi) (hw i))
  rw [← sum_mul,sum,one_mul] at b
  exact ⟨j,(b.trans aux).trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) sm))⟩


end EMG.Cascade
