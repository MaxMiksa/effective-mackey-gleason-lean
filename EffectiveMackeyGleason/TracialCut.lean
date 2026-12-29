import EffectiveMackeyGleason.Averaging
import EffectiveMackeyGleason.Compression

noncomputable section
namespace EMG.TracialCut
open Operator Averaging Finset
variable {A : Type*} [CStarAlgebra A]

structure State (A : Type*) [CStarAlgebra A] where
  t : A →L[ℝ] ℝ
  tr : Tracial t
  pos : ∀ x, 0 ≤ t (x * star x)
  norm : ‖t‖ ≤ 1

variable (T : State A)
def score (x p : A) := T.t ((x*p-p*x)*star (x*p-p*x))
def energy (e p : A) := T.t (e*p*(1-e)*p)

theorem cycle (x y z : A) : T.t (x*y*z) = T.t (z*x*y) := by
  rw [T.tr,← mul_assoc]

theorem symmetric (x p : A) : T.t (x*p*x*p) = T.t (p*x*p*x) := by
  rw [T.tr,← mul_assoc,← mul_assoc]

theorem block {p e b : A} (hp : Projection p) (he : Projection e) (hb : Projection b) :
    0 ≤ T.t (e*p*b*p) := by
  have eq : (e*p*b)*star (e*p*b) = e*p*b*p*e := by
    rw [star_mul,star_mul,hb.1.star_eq,hp.1.star_eq,he.1.star_eq,
      ← mul_assoc,← mul_assoc,mul_assoc (e*p) b b,hb.2]
  have h := T.pos (e*p*b)
  rw [eq,T.tr,← mul_assoc,← mul_assoc,← mul_assoc,he.2] at h
  exact h

omit T in
theorem complement {e : A} (he : Projection e) : Projection (1-e) :=
  ⟨by rw [IsSelfAdjoint,star_sub,star_one,he.1.star_eq],by rw [mul_sub,mul_one,sub_mul,one_mul,he.2,sub_self,sub_zero]⟩

theorem energy_nonneg {p e : A} (hp : Projection p) (he : Projection e) :
    0 ≤ energy T e p := block T hp he (complement he)

theorem symmetry (e p : A) : energy T (1-e) p = energy T e p := by
  rw [energy,energy,sub_sub_cancel,mul_assoc ((1-e)*p),T.tr ((1-e)*p),← mul_assoc]

theorem unit_score {p : A} (hp : Projection p) (u : unitary A) :
    score T u.val p = 2*(T.t p - T.t (p*act u p)) := by
  have h : (u.val*p-p*u.val)*star (u.val*p-p*u.val) =
      act u p - act u p*p - (p*act u p - p) := by
    rw [star_sub,star_mul,star_mul,hp.1.star_eq,sub_mul,mul_sub,mul_sub]
    unfold act
    simp only [← mul_assoc,hp.2]
    rw [mul_assoc u.val p p,hp.2,mul_assoc p u.val (star u.val),u.property.2,mul_one,hp.2]
  rw [score,h,map_sub,map_sub,map_sub,trace_act T.t T.tr,T.tr (act u p)]
  ring

theorem projection_score {p e : A} (hp : Projection p) (he : Projection e) :
    score T e p = 2 * energy T e p := by
  have h : (e*p-p*e)*star (e*p-p*e) = e*p*e-e*p*e*p-(p*e*p*e-p*e*p) := by
    rw [star_sub,star_mul,star_mul,hp.1.star_eq,he.1.star_eq,sub_mul,mul_sub,mul_sub]
    simp only [← mul_assoc]
    rw [mul_assoc e p p,hp.2,mul_assoc p e e,he.2]
  rw [score,h,map_sub,map_sub,map_sub,energy,mul_sub,mul_one,sub_mul,map_sub,
    T.tr (e*p) e,T.tr (p*e) p,← mul_assoc,← mul_assoc,he.2,hp.2,T.tr p e,symmetric T p e,mul_assoc e p p,hp.2]
  ring

/-- Two equal-sized subprojections in the complement, with overlap t. -/
def Cover (d b c : A) := ∃ t : A, Projection t ∧ b + c = (1-d)+t ∧
  Projection (1-b-d) ∧ Projection (1-c-d)

theorem inclusion {p d b : A} (hp : Projection p) (hb : Projection b)
    (h : Projection (1-b-d)) : T.t (d*p*b*p) ≤ energy T b p := by
  have q := block T hp h hb
  rw [sub_mul,sub_mul (a:=(1-b)*p),sub_mul,map_sub] at q
  rw [← symmetry T b p,energy,sub_sub_cancel]
  exact sub_nonneg.mp q

theorem cover_bound {d b c p : A} (hp : Projection p) (hd : Projection d)
    (hb : Projection b) (hc : Projection c) (h : Cover d b c) :
    score T d p ≤ 2*(energy T b p + energy T c p) := by
  obtain ⟨t,ht,eq,lb,lc⟩ := h
  have eq' := congrArg (fun x => T.t (d*p*x*p)) eq
  simp only [mul_add,add_mul,map_add] at eq'
  rw [projection_score T hp hd]
  change 2*energy T d p ≤ _
  have q : T.t (d*p*b*p) + T.t (d*p*c*p) = energy T d p + T.t (d*p*t*p) := eq'
  linarith only [q,block T hp hd ht,inclusion T hp hb lb,inclusion T hp hc lc]

end EMG.TracialCut
