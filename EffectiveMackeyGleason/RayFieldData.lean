import EffectiveMackeyGleason.Operator
import Mathlib.Tactic

noncomputable section
namespace EMG.RayField
open Operator
open scoped Matrix.L2OpNorm

abbrev Face := {p : Plane // IsSelfAdjoint p ∧ p*p = p}

def pole (p : Ray) : Face := ⟨p.val,p.property.1,p.property.2.1⟩

def complement (p : Ray) : Face :=
  ⟨1-p.val,
    (IsSelfAdjoint.one _).sub p.property.1,by
      rw [sub_mul,one_mul,mul_sub,mul_one,p.property.2.1,sub_self,sub_zero]⟩

def whole : Face := ⟨1,IsSelfAdjoint.one _,one_mul _⟩

theorem orthogonal {p q r : Ray} (h : p.val+q.val+r.val = 1) : p.val*q.val = 0 := by
  have s : p.val+q.val = 1-r.val := eq_sub_of_add_eq h
  have sq : (p.val+q.val)*(p.val+q.val) = p.val+q.val := by
    rw [s]
    exact (complement r).property.2
  have z : p.val*q.val + q.val*p.val = 0 := by
    rw [add_mul,mul_add,mul_add,p.property.2.1,q.property.2.1] at sq
    calc
      _ = (p.val+p.val*q.val+(q.val*p.val+q.val))-(p.val+q.val) := by abel
      _ = 0 := sub_eq_zero.mpr sq
  have a := congrArg (fun x => p.val*x) z
  have b := congrArg (fun x => x*p.val) z
  simp only [mul_add,← mul_assoc,p.property.2.1,mul_zero] at a
  simp only [add_mul,mul_assoc q.val,p.property.2.1,zero_mul] at b
  have e : p.val*q.val = q.val*p.val := by
    exact add_right_cancel (a.trans ((add_comm _ _).trans b).symm)
  rw [← e] at z
  exact (smul_right_injective Plane (by norm_num : (2:ℝ) ≠ 0))
    (by dsimp only; rw [two_smul,z,smul_zero])

variable {M : Type*} [CStarAlgebra M] {f : Proj M → ℝ} {B ε : ℝ}

def push (j : NonUnitalStarAlgHom ℂ Plane M) (p : Face) : Proj M :=
  ⟨⟨j p.val,p.property.1.map j⟩,p.property.1.map j,
    (map_mul j _ _).symm.trans (congrArg j p.property.2)⟩

def pull (j : NonUnitalStarAlgHom ℂ Plane M) (f : Proj M → ℝ) (p : Ray) :=
  f (push j (pole p))

theorem pull_borel (j : NonUnitalStarAlgHom ℂ Plane M) (hj : Function.Injective j)
    (hm : LocalBorel (readout f)) : @Measurable Ray ℝ (borel Ray) _ (pull j f) := by
  have eq : pull j f = fun p => readout f (image j p) :=
    funext fun p => (readout_proj f (push j (pole p))).symm
  rw [eq]
  exact hm j hj

theorem pull_join (j : NonUnitalStarAlgHom ℂ Plane M) (d : Datum f B ε)
    (p q r : Ray) (h : p.val+q.val+r.val = 1) :
    |pull j f p + pull j f q - f (push j (complement r))| ≤ ε := by
  have v := d.binary (push j (pole p)) (push j (pole q)) (push j (complement r))
    (by change j p.val*j q.val = 0; rw [← map_mul,orthogonal h,map_zero])
    (by
      apply Subtype.ext
      change j (1-r.val) = j p.val + j q.val
      rw [← map_add,eq_sub_of_add_eq h])
  unfold pull
  rw [abs_le] at v ⊢
  constructor <;> linarith

theorem pull_complement (j : NonUnitalStarAlgHom ℂ Plane M) (d : Datum f B ε) (r : Ray) :
    |f (push j (complement r)) + pull j f r - f (push j whole)| ≤ ε := by
  have v := d.binary (push j (complement r)) (push j (pole r)) (push j whole)
    (by
      change j (1-r.val)*j r.val = 0
      rw [← map_mul,sub_mul,one_mul,r.property.2.1,sub_self,map_zero])
    (by
      apply Subtype.ext
      change j 1 = j (1-r.val) + j r.val
      rw [← map_add,sub_add_cancel])
  unfold pull
  rw [abs_le] at v ⊢
  constructor <;> linarith

end EMG.RayField
