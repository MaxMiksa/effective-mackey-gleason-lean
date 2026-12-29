import EffectiveMackeyGleason.RayFieldGeometry
import EffectiveMackeyGleason.RayFieldCorner
import EffectiveMackeyGleason.TightCharge

noncomputable section
namespace EMG.ThreeByThree
open Operator RayField ComplexCharts NineRays
open scoped Matrix.L2OpNorm
set_option maxHeartbeats 1400000

instance matrixAlgebra : CStarAlgebra Plane where
  norm_mul_self_le := CStarRing.norm_mul_self_le

variable {f : Proj Plane → ℝ} {B ε : ℝ}

def chart := NonUnitalStarAlgHom.id ℂ Plane

theorem lines (d : Datum f B ε) :
    ∃ φ : sa Plane →L[ℝ] ℝ, ∀ p : Ray,
      |pull chart f p - φ (image chart p)| ≤ 1379/4*ε := by
  let c := 1379/4*ε
  have e : 18 * (c / 18) = c := by ring
  have b : 0 ≤ c / 18 := by have := d.error; unfold c; positivity
  have r : ∀ (s : Finset Ray) (w : Ray → ℝ), ∑ p ∈ s, w p • matrix p = 0 →
      |∑ p ∈ s, w p * pull chart f p| ≤ 18*(c/18)*∑ p ∈ s, |w p| := by
    intro s w h
    rw [e]
    have k := unrestricted_relation (I := ↥s) chart d (fun p => p.val) (fun p => w p.val)
    rw [← Finset.sum_coe_sort s (fun p => w p • matrix p)] at h
    rw [← Finset.sum_coe_sort s (fun p => w p * pull chart f p),
      ← Finset.sum_coe_sort s (fun p => |w p|)]
    exact k h
  obtain ⟨L,h⟩ := TightCharge.Balanced.linear_fit matrix (pull chart f) b r
  letI : FiniteDimensional ℝ Hermitian :=
    FiniteDimensional.of_injective matrixModel.val matrixModel.faithful
  have inj : Function.Injective (inclusion chart) := fun _ _ h =>
    Subtype.ext (congrArg (fun x : sa Plane => x.val) h)
  obtain ⟨φ,hφ⟩ := continuous_extension (V := Hermitian) (W := sa Plane) (inclusion chart) inj L
  refine ⟨φ,fun p => ?_⟩
  change |pull chart f p - φ (inclusion chart (matrix p))| ≤ c
  rw [hφ,← e]
  exact h p

variable {φ : sa Plane →L[ℝ] ℝ}

/-- A rank-sensitive estimate, including the zero projection. -/
theorem promote (d : Datum f B ε) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p : Ray, |pull chart f p - φ (image chart p)| ≤ c)
    (k : ℕ) (p : Face) (hsize : p.val.trace.re ≤ k) :
    |f (push chart p) - φ (push chart p).val| ≤ k*c + (k-1:ℕ)*ε := by
  have he := d.error
  induction k generalizing p with
  | zero =>
    have hz : p.val = 0 := by
      by_contra hne
      norm_num at hsize
      linarith [trace_lower p hne]
    have e : push chart p = zeroProj Plane := Subtype.ext (Subtype.ext hz)
    rw [e,d.zero,show (zeroProj Plane).val = 0 from rfl,map_zero]
    simp
  | succ k ih =>
    by_cases hz : p.val = 0
    · have e : push chart p = zeroProj Plane := Subtype.ext (Subtype.ext hz)
      rw [e,d.zero,show (zeroProj Plane).val = 0 from rfl,map_zero,sub_zero,abs_zero]
      positivity
    obtain ⟨r,q,e,o,t⟩ := peel p hz
    have a : |f (push chart (pole r)) - φ (push chart (pole r)).val| ≤ c := h r
    by_cases z : q.val = 0
    · rw [z,add_zero] at e
      rw [show p = pole r from Subtype.ext e]
      exact a.trans ((le_mul_of_one_le_left hc (by simp)).trans
        (le_add_of_nonneg_right (by positivity)))
    have b : (push chart p).val = (push chart (pole r)).val + (push chart q).val :=
      Subtype.ext e
    have u := d.binary (push chart (pole r)) (push chart q) (push chart p) o b
    push_cast at hsize
    have i := ih q (by linarith)
    have hk : 1 ≤ k := by
      have : (1 : ℝ) ≤ k := by linarith [trace_lower q z]
      exact_mod_cast this
    rw [b,map_add,Nat.succ_sub_one,Nat.cast_succ]
    rw [Nat.cast_sub hk,Nat.cast_one] at i
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp a,abs_le.mp u,abs_le.mp i]

theorem unrestricted (d : Datum f B ε) :
    ∃ φ : sa Plane →L[ℝ] ℝ, ∀ p : Proj Plane, |f p - φ p.val| ≤ 4145/4*ε := by
  obtain ⟨φ,h⟩ := lines d
  refine ⟨φ,fun p => ?_⟩
  let q : Face := ⟨p.val.val,p.property⟩
  have e := promote d (mul_nonneg (by norm_num) d.error) h 3 q (by simpa using trace_upper q)
  norm_num at e
  exact e.trans (by linarith)

theorem local_borel (d : Datum f B ε) (hm : LocalBorel (readout f)) :
    ∃ φ : sa Plane →L[ℝ] ℝ, ∀ p : Proj Plane, |f p - φ p.val| ≤ 211/8*ε := by
  obtain ⟨φ,_,h⟩ := corner_fit chart (fun _ _ e => e) d hm
  exact ⟨φ,fun p => h ⟨p.val.val,p.property⟩⟩

end EMG.ThreeByThree
