import EffectiveMackeyGleason.Operator
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.NoncommRing
open Finset Set

noncomputable section
namespace EMG.Averaging
variable {A : Type*} [CStarAlgebra A] {I : Type*}

def act (u : unitary A) (x : A) := u.val * x * star u.val
def orbit (p : I → A) : Set (I → A) := Set.range fun u : unitary A => fun i => act u (p i)

theorem unit_le (u : unitary A) : ‖u.val‖ ≤ 1 := by
  have h : star u.val * u.val = 1 := u.property.1
  have k : ‖star u.val * u.val‖ = ‖u.val‖ * ‖u.val‖ := CStarRing.norm_star_mul_self
  rw [h] at k
  by_cases e : (1:A) = 0
  · rw [e,norm_zero] at k
    nlinarith
  haveI : Nontrivial A := ⟨1,0,e⟩
  rw [norm_one] at k
  nlinarith

theorem contract (u : unitary A) (x : A) (r : ℝ) :
    ‖act u x - r • (1:A)‖ ≤ ‖x - r • (1:A)‖ := by
  have h : u.val * star u.val = 1 := u.property.2
  have e : act u x - r • (1:A) = act u (x-r • 1) := by
    rw [act,act,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,h]
  rw [e,act]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (by rw [norm_star]; exact unit_le u)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_le u))))

theorem stable {p y : I → A} (hy : y ∈ convexHull ℝ (orbit p)) (u : unitary A) :
    (fun i => act u (y i)) ∈ convexHull ℝ (orbit p) := by
  let f : (I → A) →ₗ[ℝ] (I → A) :=
    { toFun := fun z i => act u (z i)
      map_add' := by intro x y; ext i; simp [act,mul_add,add_mul]
      map_smul' := by intro t x; ext i; simp [act,mul_smul_comm,smul_mul_assoc] }
  have sub : orbit p ⊆ f ⁻¹' (convexHull ℝ (orbit p)) := by
    rintro _ ⟨v,rfl⟩
    apply subset_convexHull ℝ (orbit p)
    refine ⟨u*v,?_⟩
    funext i
    change (u.val*v.val) * p i * star (u.val*v.val) = act u (act v (p i))
    simp only [act,star_mul,mul_assoc]
  exact convexHull_min sub ((convex_convexHull ℝ (orbit p)).linear_preimage f) hy

variable (τ : A →L[ℝ] ℝ)

def Tracial : Prop := ∀ x y, τ (x*y) = τ (y*x)

def Dixmier : Prop :=
  ∀ x : A, τ x • (1:A) ∈ closure (convexHull ℝ (Set.range fun u : unitary A => act u x))

theorem trace_act (tr : Tracial τ) (u : unitary A) (x : A) : τ (act u x) = τ x := by
  rw [act,tr,mul_assoc (star u.val) u.val x |>.symm,u.property.1,one_mul]

theorem trace_hull (tr : Tracial τ) {p y : I → A} (hy : y ∈ convexHull ℝ (orbit p)) (i : I) :
    τ (y i) = τ (p i) := by
  let S := {z : I → A | τ (z i) = τ (p i)}
  have h : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change τ (x i) = _ at hx
    change τ (y i) = _ at hy
    change τ (a • x i + b • y i) = _
    rw [map_add,map_smul,map_smul,hx,hy,← add_smul,hab,one_smul]
  apply convexHull_min (t:=S) _ h hy
  rintro _ ⟨u,rfl⟩
  exact trace_act τ tr u _

theorem simultaneous (tr : Tracial τ) (d : Dixmier τ) (p : I → A)
    {δ : ℝ} (hδ : 0 < δ) (s : Finset I) :
    ∃ y ∈ convexHull ℝ (orbit p), ∀ i ∈ s, ‖y i - τ (p i) • (1:A)‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_,subset_convexHull ℝ (orbit p) (Set.mem_range_self 1),by simp⟩
  | @insert i s _ ih =>
    obtain ⟨y,hy,h⟩ := ih
    let S := {v : I → A | ∀ j ∈ s, ‖v j - τ (p j) • (1:A)‖ ≤ δ}
    have hs : Convex ℝ S := by
      intro v hv w hw a b ha hb ht j hj
      change ‖a • v j + b • w j - τ (p j) • (1:A)‖ ≤ _
      have l := convex_closedBall (τ (p j) • (1:A)) δ
        (x:=v j) (y:=w j) (by rw [Metric.mem_closedBall,dist_eq_norm]; exact hv j hj)
        (by rw [Metric.mem_closedBall,dist_eq_norm]; exact hw j hj) ha hb ht
      rwa [Metric.mem_closedBall,dist_eq_norm] at l
    let ev : (I → A) →ₗ[ℝ] A := LinearMap.proj i
    have sub : Set.range (fun u : unitary A => act u (y i)) ⊆
        ev '' (convexHull ℝ (orbit p) ∩ S) := by
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨stable hy u,fun j hj => (contract u _ _).trans (h j hj)⟩,rfl⟩
    obtain ⟨z,hz,close⟩ := Metric.mem_closure_iff.mp (d (y i)) δ hδ
    obtain ⟨v,⟨hv,ok⟩,rfl⟩ := convexHull_min sub
      (((convex_convexHull ℝ _).inter hs).linear_image ev) hz
    refine ⟨v,hv,?_⟩
    rw [trace_hull τ tr hy,dist_comm,dist_eq_norm] at close
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact close.le
    · exact ok j hj

end EMG.Averaging
