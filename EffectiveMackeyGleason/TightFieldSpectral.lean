import EffectiveMackeyGleason.TightFieldGeometry
import Mathlib.Tactic.Module

noncomputable section
namespace EMG.TightField
open Real
open scoped RealInnerProductSpace

variable {a b c e H : ℝ}

/-- Orthogonalization by a shear preserving a signed sum of two squares. -/
theorem shear (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    ∃ k : ℝ, 0 < 1-b*k^2 ∧ a-k-b*k+b*k^2*a = 0 := by
  let f := fun k : ℝ => a-k-b*k+b*k^2*a
  obtain ⟨k,hk,h⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn f _ by unfold f; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) by
      unfold f
      constructor <;> nlinarith)
  have h₁ : k^2 ≤ 1 := by nlinarith [hk.1,hk.2]
  exact ⟨k,by nlinarith,h⟩

variable {E Ω W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem normalized_line {x z : UnitField Ω E} (ang : Angle x z a) (ha : 0 < a) (ha' : a < 1)
    (t : ℝ) (Q : (Ω → E) →ₗ[ℝ] (Ω → E) →ₗ[ℝ] W) :
    ∃ p : Circle x z, 0 < 1-2*t*a+t^2 ∧
      (1-2*t*a+t^2) • Q p.val.val p.val.val = Q (x.val-t • z.val) (x.val-t • z.val) := by
  let u := 1-2*t*a+t^2
  have hu : 0 < u := by unfold u; nlinarith [sq_nonneg (t-a)]
  let y := x.val-t • z.val
  have norm (w) : ⟪y w,y w⟫ = u := by
    simp only [y,Pi.sub_apply,Pi.smul_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm (x.val w) (z.val w),
      x.property w,z.property w,ang w]
    unfold u
    ring
  let r := (√u)⁻¹
  have hr : r*(r*u) = 1 := by
    unfold r
    have hp := sqrt_pos_of_pos hu
    field_simp
  have unit (w) : ⟪(r • y) w,(r • y) w⟫ = 1 := by
    rw [Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,norm,hr]
  refine ⟨⟨⟨r • y,unit⟩,r,-(r*t),?_⟩,hu,?_⟩
  · change r • (x.val-t • z.val) = _
    rw [smul_sub,smul_smul,neg_smul,sub_eq_add_neg]
  · change u • Q (r • y) (r • y) = Q y y
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,smul_smul,
      show u*r*r = 1 by linarith,one_smul]

theorem spectral_lines {x z : UnitField Ω E} (ang : Angle x z a) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hc : a^2 = (1+c)/2)
    (Q : (Ω → E) →ₗ[ℝ] (Ω → E) →ₗ[ℝ] W) :
    ∃ (p q : Circle x z) (l r : ℝ), 0 ≤ l ∧ r ≤ 0 ∧ l+r = 1-b ∧ l*r = -b*((1-c)/2) ∧
      Q x.val x.val - b • Q z.val z.val - l • Q p.val.val p.val.val -
        r • Q q.val.val q.val.val = 0 := by
  obtain ⟨k,hd,hk⟩ := shear ha ha' hb hb'
  obtain ⟨p,hu,hp⟩ := normalized_line ang ha ha' (b*k) Q
  have rev : Angle z x a := fun w => (real_inner_comm _ _).trans (ang w)
  obtain ⟨q,hv,hq⟩ := normalized_line rev ha ha' k Q
  let q' : Circle x z := ⟨q.val,by
    obtain ⟨s,t,ht⟩ := q.property
    exact ⟨t,s,ht.trans (add_comm _ _)⟩⟩
  let u := 1-2*(b*k)*a+(b*k)^2
  let v := 1-2*k*a+k^2
  let d := 1-b*k^2
  have det : u*v = (1-a^2)*d^2 := by
    unfold u v d
    linear_combination (a-k-b*k+b*k^2*a)*hk
  have tr : u-b*v = (1-b)*d := by unfold u v d; ring
  have hd' : 0 < d := hd
  have hp' : 0 < u := hu
  have hq' : 0 < v := hv
  refine ⟨p,q',u/d,-b*v/d,by positivity,div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hq'.le) hd'.le,?_,?_,?_⟩
  · rw [← add_div,div_eq_iff hd'.ne']
    linarith
  · rw [div_mul_div_comm,div_eq_iff (mul_ne_zero hd'.ne' hd'.ne')]
    rw [show (1-c)/2 = 1-a^2 by linarith]
    linear_combination -b*det
  · apply (smul_right_injective W hd'.ne')
    dsimp only
    rw [smul_zero,smul_sub,smul_sub,smul_smul,smul_smul,
      mul_div_cancel₀ _ hd'.ne',mul_div_cancel₀ _ hd'.ne']
    change d • (Q x.val x.val - b • Q z.val z.val) - u • Q p.val.val p.val.val -
      (-b*v) • Q q.val.val q.val.val = 0
    rw [mul_smul,show u • Q p.val.val p.val.val = _ from hp,
      show v • Q q.val.val q.val.val = _ from hq]
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
    unfold d
    module

variable {Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Spectrum W} {A : Spectrum Y} {C : Basis S A I}
    {P : UnitField Ω E → W} {h : W → ℝ}

def RealCopies (P : UnitField Ω E → W) (h : W → ℝ) (a H e : ℝ) : Prop :=
  ∀ x z, Angle x z a → SharpScalar.Relation (I := Fin 4)
    (fun y : Circle x z => P y.val) (fun y => h (P y.val)) (H*e)

theorem real_step (s : RealCopies P h a H e)
    (Q : (Ω → E) →ₗ[ℝ] (Ω → E) →ₗ[ℝ] W) (form : ∀ x, P x = Q x.val x.val)
    {x z} (ang : Angle x z a) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hc : a^2 = (1+c)/2) :
    SharpField.Step (h ∘ P) x z b (SharpField.chord c b) H e := by
  let X : Circle x z := ⟨x,1,0,by simp⟩
  let Z : Circle x z := ⟨z,0,1,by simp⟩
  obtain ⟨p,q,l,r,hl,hr,ht,hp,eq⟩ := spectral_lines ang ha ha' hb hb' hc Q
  have id : P X.val - b • P Z.val - l • P p.val - r • P q.val = 0 := by
    simp only [form]
    exact eq
  obtain ⟨u,v,t,w,cost,err⟩ := SharpField.spectral_step (x := X) (z := Z) (p := p)
    (q := q) (s x z ang) hb.le id hl hr ht hp
  exact ⟨u.val,v.val,t,w,cost,err⟩

theorem rank_steps [FiniteDimensional ℝ E] (dim : 3 ≤ Module.finrank ℝ E) (i : Branch)
    (s : RealCopies P h (√((1+0.886)/2)) i.realH e)
    (Q : (Ω → E) →ₗ[ℝ] (Ω → E) →ₗ[ℝ] W) (form : ∀ x, P x = Q x.val x.val)
    (axis : ∀ x : UnitField Ω E, ∃ r, Anchor C h i.realH e (P r) ∧
      ∀ w, 0.886 ≤ ⟪x.val w,r.val w⟫) : RankSteps C P i h e := by
  let t : ℝ := √((1+0.886)/2)
  have ht : t^2 = (1+0.886)/2 := sq_sqrt (by norm_num)
  have hp : 0 < t := by unfold t; positivity
  have hl : t < 1 := by nlinarith
  intro x
  obtain ⟨r,hr,near⟩ := axis x
  obtain ⟨z,hx,hz⟩ := field_bridge dim x r hp (fun w => by linarith [near w])
  refine ⟨z,r,real_step s Q form hx hp hl ?_ ?_ ht,real_step s Q form hz hp hl ?_ ?_ ht,hr⟩
    <;> cases i <;> norm_num [Branch.rankB,Branch.rankD]

end EMG.TightField
