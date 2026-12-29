import EffectiveMackeyGleason.TightFieldSpectral
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace EMG.TightField
open scoped RealInnerProductSpace
open Real

abbrev Space := EuclideanSpace ℝ (Fin 3)

def Pattern (v : Space) : Prop :=
  ∃ a : ℝ, ∀ j, v j = 0 ∨ |v j| = a

def SignedAxis (v : Space) : Prop :=
  ∃ j, |v j| = 1 ∧ ∀ k, k ≠ j → v k = 0

theorem coordinates (x y : Space) (p : Equiv.Perm (Fin 3)) :
    ⟪x,y⟫ = x (p 0)*y (p 0) + x (p 1)*y (p 1) + x (p 2)*y (p 2) := by
  have h : ⟪x,y⟫ = ∑ j, y j*x j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  rw [h,← Equiv.sum_comp p]
  simp [Fin.sum_univ_succ]
  ring

theorem sorted (x : Space) (hx : ⟪x,x⟫ = 1) :
    ∃ p : Equiv.Perm (Fin 3), |x (p 1)| ≤ |x (p 0)| ∧ |x (p 2)| ≤ |x (p 1)| ∧
      |x (p 0)|^2+|x (p 1)|^2+|x (p 2)|^2 = 1 := by
  let f := fun j => -|x j|
  refine ⟨Tuple.sort f,neg_le_neg_iff.mp (Tuple.monotone_sort f (by decide : (0:Fin 3) ≤ 1)),
    neg_le_neg_iff.mp (Tuple.monotone_sort f (by decide : (1:Fin 3) ≤ 2)),?_⟩
  rw [coordinates x x (Tuple.sort f)] at hx
  rw [sq_abs,sq_abs,sq_abs]
  simpa only [pow_two] using hx

def polarity (x : ℝ) := if x < 0 then (-1:ℝ) else 1

theorem polarity_abs (x) : |polarity x| = 1 := by unfold polarity; split <;> norm_num

theorem polarity_mul (x) : x*polarity x = |x| := by
  unfold polarity
  split
  · rw [abs_of_neg ‹_›]; ring
  · rw [abs_of_nonneg (le_of_not_gt ‹_›),mul_one]

theorem six_axes (x : Space) (hx : ⟪x,x⟫ = 1) :
    ∃ r : Space, ⟪r,r⟫ = 1 ∧ SignedAxis r ∧ 1/√3 ≤ ⟪x,r⟫ := by
  obtain ⟨p,h₁,h₂,eq⟩ := sorted x hx
  let j := p 0
  let r : Space := EuclideanSpace.single j (polarity (x j))
  refine ⟨r,?_,⟨j,?_,?_⟩,?_⟩
  · rw [real_inner_self_eq_norm_mul_norm]
    simp [r,polarity_abs]
  · simp [r,polarity_abs]
  · intro k hk
    simp [r,hk]
  · have t : ⟪x,r⟫ = |x j| := by
      simp [r,EuclideanSpace.inner_single_right,mul_comm,polarity_mul]
    rw [t,div_le_iff₀ (by positivity)]
    have bound : 1 ≤ 3*|x j|^2 := by
      unfold j
      nlinarith [abs_nonneg (x (p 2))]
    have sq : 1 ≤ (|x j| *√3)^2 := by
      rw [mul_pow,sq_sqrt (by norm_num)]
      linarith
    nlinarith [show 0 ≤ |x j| *√3 by positivity]

theorem mask (x : Space) (p : Equiv.Perm (Fin 3)) (u v w : ℝ)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1)
    (hs : 0 < u+v+w)
    (large : √(u+v+w)*0.886 ≤ |x (p 0)| *u+|x (p 1)| *v+|x (p 2)| *w) :
    ∃ r : Space, ⟪r,r⟫ = 1 ∧ Pattern r ∧ 0.886 ≤ ⟪x,r⟫ := by
  let a := √(u+v+w)
  have ha : 0 < a := sqrt_pos_of_pos hs
  let m : Fin 3 → ℝ := ![u,v,w]
  let r : Space := (WithLp.equiv 2 _).symm (fun j => polarity (x j)*m (p.symm j)/a)
  have val (i) : r (p i) = polarity (x (p i))*m i/a := by
    change polarity (x (p i))*m (p.symm (p i))/a = _
    rw [p.symm_apply_apply]
  have bits (i) : m i = 0 ∨ m i = 1 := by
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have sq (i) : r (p i)*r (p i) = m i/(u+v+w) := by
    rw [val,← pow_two,div_pow,mul_pow,← sq_abs (polarity _),polarity_abs,
      show a^2 = _ from sq_sqrt hs.le]
    rcases bits i with e|e <;> simp [e]
  have prod (i) : x (p i)*r (p i) = |x (p i)| *m i/a := by
    rw [val,← mul_div_assoc,← mul_assoc,polarity_mul]
  refine ⟨r,?_,⟨1/a,?_⟩,?_⟩
  · rw [coordinates r r p,sq,sq,sq,← add_div,← add_div]
    exact div_self hs.ne'
  · intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [val]
    rcases bits i with e|e
    · left; simp [e]
    · right; rw [e,mul_one,abs_div,polarity_abs,abs_of_pos ha]
  · rw [coordinates x r p,prod,prod,prod,← add_div,← add_div,le_div_iff₀ ha,mul_comm]
    exact large

theorem anchor_choice (x : Space) (hx : ⟪x,x⟫ = 1) :
    ∃ r : Space, ⟪r,r⟫ = 1 ∧ Pattern r ∧ 0.886 ≤ ⟪x,r⟫ := by
  obtain ⟨p,h₁,h₂,eq⟩ := sorted x hx
  let a := |x (p 0)|
  let b := |x (p 1)|
  let c := |x (p 2)|
  by_cases one : 0.886 ≤ a
  · apply mask x p 1 0 0 (by simp) (by simp) (by simp) (by norm_num)
    simpa using one
  by_cases two : √2*0.886 ≤ a+b
  · apply mask x p 1 1 0 (by simp) (by simp) (by simp) (by norm_num)
    norm_num at two ⊢
    exact two
  apply mask x p 1 1 1 (by simp) (by simp) (by simp) (by norm_num)
  simp only [mul_one,show (1:ℝ)+1+1 = 3 by norm_num]
  apply le_of_not_gt
  intro three
  have i : a < 0.886 := lt_of_not_ge one
  have j : a+b < √2*0.886 := lt_of_not_ge two
  have k : a+b+c < √3*0.886 := three
  let t := max a (max ((a+b)/√2) ((a+b+c)/√3))
  have small : t < 0.886 := max_lt i (max_lt
    ((div_lt_iff₀ (by positivity)).mpr (by linarith))
    ((div_lt_iff₀ (by positivity)).mpr (by linarith)))
  have l : (a+b)/√2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have r : (a+b+c)/√3 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  exact (not_le.mpr small) (SharpField.thirteen_axes h₁ h₂ (abs_nonneg _) eq (le_max_left _ _)
    (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp l)
    (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp r))


variable {W Y I Ω : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Spectrum W} {A : Spectrum Y}
    {C : Basis S A I} {h : W → ℝ} {e : ℝ}

theorem six_axis_steps (i : Branch) (R : UnitField Ω Space → W × W)
    (s : BlochCopies R h i.complexH e) (L : (Ω → Space) →ₗ[ℝ] W)
    (diff : ∀ x, (R x).1 - (R x).2 = L x.val)
    (axis : ∀ r : UnitField Ω Space, (∀ w, SignedAxis (r.val w)) → Axis C (R r)) :
    BlochSteps C R i h e := by
  apply bloch_steps (by simp [Space]) i s L diff
  intro x
  choose r hr pat near using fun w => six_axes (x.val w) (x.property w)
  exact ⟨⟨r,hr⟩,axis _ pat,near⟩

theorem thirteen_axis_steps (i : Branch) (P : UnitField Ω Space → W)
    (s : RealCopies P h (√((1+0.886)/2)) i.realH e)
    (Q : (Ω → Space) →ₗ[ℝ] (Ω → Space) →ₗ[ℝ] W) (form : ∀ x, P x = Q x.val x.val)
    (axis : ∀ r : UnitField Ω Space, (∀ w, Pattern (r.val w)) → Anchor C h i.realH e (P r)) :
    RankSteps C P i h e := by
  apply rank_steps (by simp [Space]) i s Q form
  intro x
  choose r hr pat near using fun w => anchor_choice (x.val w) (x.property w)
  exact ⟨⟨r,hr⟩,axis _ pat,near⟩

end EMG.TightField
