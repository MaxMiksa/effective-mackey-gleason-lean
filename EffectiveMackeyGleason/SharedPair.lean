import EffectiveMackeyGleason.SharedCosts
import EffectiveMackeyGleason.TightFieldBasis
import EffectiveMackeyGleason.Pair

/-! A single bounded functional on the algebra of a pair. -/
noncomputable section
namespace EMG.SharedPair
open SharedCosts

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Spectrum X} {A : Spectrum W}
  {m : X → ℝ} {B e K : ℝ} {F : TightField.Frame S A}

/-- Four common atoms and two generic corners, padded with zero. -/
structure Pieces (F : TightField.Frame S A) (m : X → ℝ) where
  atoms : Fin 4 → W → X
  value : Fin 4 → W →L[ℝ] ℝ
  atomic : ∀ i p, A.proj p → m (atoms i p) = value i p
  first : W →L[ℝ] X
  second : W →L[ℝ] X
  pieces : ∀ p, A.proj p →
    let l := [atoms 0 p,atoms 1 p,atoms 2 p,atoms 3 p,first p,second p]
    Cut S l ∧ l.sum = F.push p

def Corner (A : Spectrum W) (m : X → ℝ) (L : W →L[ℝ] X) (K e : ℝ) : Prop :=
  ∃ φ : W →L[ℝ] ℝ, Fits A (m ∘ L) φ ((K+30)*e)

theorem corner_of_fit {L : W →L[ℝ] X} {P : X → Prop}
    (mem : ∀ p, A.proj p → P (L p))
    (fit : ∃ φ : X →L[ℝ] ℝ, ∀ p, P p → |m p - φ p| ≤ (K+30)*e) :
    Corner A m L K e := by
  obtain ⟨φ,h⟩ := fit
  exact ⟨φ.comp L,fun p hp => h _ (mem p hp)⟩

def Estimate (F : TightField.Frame S A) (m : X → ℝ) (B e D : ℝ) : Prop :=
  ∃ φ : W →L[ℝ] ℝ, Fits A (m ∘ F.push) φ (D*e) ∧ ‖φ‖ ≤ 2*(B+D*e) ∧
    ∀ p q, A.proj p → A.proj q →
      |m (F.push p) - m (F.push q)| ≤ 2*(B+D*e)*‖p-q‖ + 2*D*e

theorem single (d : Data S m B e) (w : Pieces F m) (hk : 0 ≤ K)
    (left : Corner A m w.first K e) (right : Corner A m w.second K e) :
    Estimate F m B e (5+2*(K+30)) := by
  obtain ⟨L,hL⟩ := left
  obtain ⟨R,hR⟩ := right
  let φ := w.value 0 + w.value 1 + w.value 2 + w.value 3 + L + R
  have fit : Fits A (m ∘ F.push) φ ((5+2*(K+30))*e) := by
    intro p hp
    obtain ⟨a,b⟩ := w.pieces p hp
    have h := reassemble d a
    rw [b] at h
    have t := abs_le.mp h.2
    have u := abs_le.mp (hL p hp)
    have v := abs_le.mp (hR p hp)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
      List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,w.atomic _ _ hp] at t
    simp only [φ,Function.comp_apply,ContinuousLinearMap.add_apply] at u v ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hn := fit_norm (F.data d) (mul_nonneg (by positivity) d.error_nonneg) fit
  refine ⟨φ,fit,hn,?_⟩
  intro p q hp hq
  have t := (φ.le_opNorm (p-q)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [Real.norm_eq_abs,map_sub] at t
  have u := abs_le.mp (fit p hp)
  have v := abs_le.mp (fit q hq)
  simp only [Function.comp_apply] at u v
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp t]

theorem complex (b : Bool) (d : Data S m B e) (w : Pieces F m)
    (left : Corner A m w.first (complexOdd b) e) (right : Corner A m w.second (complexOdd b) e) :
    Estimate F m B e (complexD b) :=
  single d w (by cases b <;> norm_num [complexOdd]) left right

theorem real (b : Bool) (d : Data S m B e) (w : Pieces F m)
    (left : Corner A m w.first (realOdd b) e) (right : Corner A m w.second (realOdd b) e) :
    Estimate F m B e (realD b) :=
  single d w (by cases b <;> norm_num [realOdd,rank]) left right

end EMG.SharedPair
