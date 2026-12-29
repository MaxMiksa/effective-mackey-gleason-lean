import EffectiveMackeyGleason.Operator
import EffectiveMackeyGleason.Proper
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace EMG.Operator
open Finset
variable {M : Type*} [CStarAlgebra M] {e f x y p q : M}

def crossPart (x : M) : sa M :=
  ⟨x + star x, by show star (x + star x) = _; rw [star_add, star_star, add_comm]⟩

theorem cross_add (x y : M) : crossPart (x+y) = crossPart x + crossPart y := by
  apply Subtype.ext
  change x+y+star (x+y) = x+star x+(y+star y)
  rw [star_add]
  abel

theorem cross_smul (r : ℝ) (x : M) : crossPart (r • x) = r • crossPart x := by
  apply Subtype.ext
  change r • x + star (r • x) = r • (x + star x)
  rw [star_smul,star_trivial,smul_add]

theorem reverse_zero (he : Projection e) (hf : Projection f) (h : e*f = 0) : f*e = 0 := by
  have t := congrArg star h
  rw [star_mul,he.1,hf.1,star_zero] at t
  exact t

theorem cut_compl (he : Projection e) : Projection (1-e) := by
  refine ⟨IsSelfAdjoint.one _ |>.sub he.1, ?_⟩
  rw [mul_sub,mul_one,sub_mul,one_mul,he.2,sub_self,sub_zero]

theorem cut_norm (he : Projection e) (x : M) : ‖e*x‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (projection_unit he))

theorem norm_cut (he : Projection e) (x : M) : ‖x*e‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (projection_unit he))

theorem perpendicular_norm (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (h : x*y = 0) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x+y‖ ≤ 1 := by
  nontriviality M
  have k : y*x = 0 := by
    have t := congrArg star h
    rw [star_mul,hx,hy,star_zero] at t
    exact t
  have power (n : ℕ) : (x+y)^(n+1) = x^(n+1)+y^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have i : x^(n+1)*y = 0 := by rw [pow_succ,mul_assoc,h,mul_zero]
      have j : y^(n+1)*x = 0 := by rw [pow_succ,mul_assoc,k,mul_zero]
      rw [pow_succ,ih,add_mul,mul_add,mul_add,i,j,add_zero,zero_add,← pow_succ,← pow_succ]
  apply le_of_not_gt
  intro bad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2:ℝ) bad
  have big := hn.trans_le (pow_le_pow_right₀ bad.le (Nat.lt_two_pow_self (n:=n)).le)
  have eq : ‖(x+y)^(2^n)‖ = ‖x+y‖^(2^n) := by
    simpa only [NNReal.coe_pow,coe_nnnorm] using congrArg NNReal.toReal ((hx.add hy).nnnorm_pow_two_pow n)
  rw [← eq] at big
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^n ≠ (0:ℕ) by positivity)
  rw [hm,power] at big
  have u := (norm_pow_le x (m+1)).trans (pow_le_one₀ (norm_nonneg _) a)
  have v := (norm_pow_le y (m+1)).trans (pow_le_one₀ (norm_nonneg _) b)
  linarith [norm_add_le (x^(m+1)) (y^(m+1))]

theorem cross_unit (h : x*x = 0) (a : ‖x‖ ≤ 1) : ‖crossPart x‖ ≤ 1 := by
  have k : star x * star x = 0 := by simpa only [star_mul,star_zero] using congrArg star h
  have d : x * star x * (star x * x) = 0 := by
    rw [mul_assoc,← mul_assoc (star x),k,zero_mul,mul_zero]
  have b := perpendicular_norm (IsSelfAdjoint.mul_star_self x)
    (IsSelfAdjoint.star_mul_self x) d (by rw [CStarRing.norm_self_mul_star]; nlinarith [norm_nonneg x])
    (by rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg x])
  change ‖x+star x‖ ≤ 1
  have c := CStarRing.norm_star_mul_self (x:=x+star x)
  rw [star_add,star_star,add_mul,mul_add,mul_add,h,k,zero_add,add_zero,add_comm (star x * x)] at c
  nlinarith

def mirror (e : M) := 1-e-e

theorem mirror_self (he : Projection e) : IsSelfAdjoint (mirror e) :=
  (cut_compl he).1.sub he.1

theorem mirror_sq (he : Projection e) : mirror e * mirror e = 1 := by
  simp only [mirror,sub_mul,mul_sub,mul_one,one_mul,he.2]
  abel

def turn (he : Projection e) : M →⋆ₐ[ℝ] M where
  toFun z := mirror e * z * mirror e
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,add_mul]
  map_one' := by rw [mul_one,mirror_sq he]
  map_mul' := by
    intro a b
    simp only [mul_assoc]
    rw [← mul_assoc (mirror e) (mirror e),mirror_sq he,one_mul]
  commutes' := by
    intro r
    rw [← Algebra.commutes, mul_assoc,mirror_sq he,mul_one]
  map_star' := by
    intro a
    rw [star_mul,star_mul,mirror_self he,mul_assoc]

theorem turn_apply (he : Projection e) (x : M) : turn he x = mirror e * x * mirror e := rfl

theorem turn_twice (he : Projection e) (x : M) : turn he (turn he x) = x := by
  rw [turn_apply,turn_apply,← mul_assoc,← mul_assoc,mirror_sq he,one_mul,mul_assoc,mirror_sq he,mul_one]

theorem turn_proj (he : Projection e) (hp : Projection p) : Projection (turn he p) :=
  ⟨hp.1.map _,by rw [← map_mul,hp.2]⟩

theorem turn_neg (he : Projection e) (a : e*x = x) (b : x*e = 0) :
    turn he x = -x := by
  simp only [turn_apply,mirror,sub_mul,mul_sub,one_mul,mul_one,a,b]
  abel

theorem turn_cross (he : Projection e) (a : e*x = x) (b : x*e = 0) :
    turn he (x+star x) = -(x+star x) := by
  rw [map_add,map_star,turn_neg he a b,star_neg,neg_add]

def arc (t : ℝ) := Real.sqrt (1-t*t)

theorem arc_sq (hx : IsSelfAdjoint x) (b : ‖x‖ ≤ 1) :
    cfc arc x * cfc arc x = 1-x*x := by
  nontriviality M
  have hc : Continuous arc := by unfold arc; fun_prop
  rw [← cfc_mul _ _ _ hc.continuousOn hc.continuousOn]
  have eq : Set.EqOn (fun t => arc t * arc t) (fun t => 1-t*t) (spectrum ℝ x) := by
    intro t ht
    have l := (spectrum.norm_le_norm_of_mem ht).trans b
    rw [Real.norm_eq_abs,abs_le] at l
    exact Real.mul_self_sqrt (by nlinarith)
  rw [cfc_congr eq,cfc_sub (fun _ : ℝ => 1) (fun t => t*t),cfc_const_one ℝ x hx,
    cfc_mul (fun t : ℝ => t) (fun t => t),cfc_id' ℝ x hx]

theorem turn_arc (he : Projection e) (hx : IsSelfAdjoint x) (h : turn he x = -x) :
    turn he (cfc arc x) = cfc arc x := by
  have c : Continuous (turn he) := by change Continuous (fun z => mirror e * z * mirror e); fun_prop
  have hc : Continuous arc := by unfold arc; fun_prop
  rw [StarAlgHom.map_cfc _ _ _ hc.continuousOn c hx (hx.map _),h,
    ← cfc_id' ℝ x hx]
  rw [← cfc_neg, cfc_id' ℝ x hx, ← cfc_comp arc (fun t : ℝ => -t) x hx hc.continuousOn]
  apply cfc_congr
  intro t _
  simp [arc]

theorem mirror_fix (he : Projection e) (h : turn he x = x) :
    mirror e * x = x * mirror e := by
  have t := congrArg (fun z => z * mirror e) h
  change mirror e * x * mirror e * mirror e = x * mirror e at t
  rwa [mul_assoc,mirror_sq he,mul_one] at t

theorem turn_fixed (he : Projection e) (h : mirror e * x = x * mirror e) :
    turn he x = x := by
  rw [turn_apply,h,mul_assoc,mirror_sq he,mul_one]

theorem turn_mirror (he : Projection e) (hf : Projection f) (h : e*f = 0) :
    turn hf (mirror e) = mirror e := by
  apply turn_fixed
  simp only [mirror,sub_mul,mul_sub,one_mul,mul_one,h,reverse_zero he hf h]
  abel

theorem arc_symmetry (he : Projection e) (hx : IsSelfAdjoint x) (b : ‖x‖ ≤ 1)
    (h : turn he x = -x) :
    IsSelfAdjoint (x + mirror e * cfc arc x) ∧
    (x + mirror e * cfc arc x) * (x + mirror e * cfc arc x) = 1 := by
  have a := mirror_fix he (turn_arc he hx h)
  have c : IsSelfAdjoint (cfc arc x) := cfc_predicate _ _
  have d : mirror e * x = -(x * mirror e) := by
    have t := congrArg (fun z => z * mirror e) h
    change mirror e * x * mirror e * mirror e = -x * mirror e at t
    rwa [mul_assoc,mirror_sq he,mul_one,neg_mul] at t
  have k := (cfc_commute_cfc arc (fun r : ℝ => r) x).eq
  rw [cfc_id' ℝ x hx] at k
  refine ⟨hx.add ?_,?_⟩
  · show star _ = _
    rw [star_mul,c,mirror_self he,a]
  · have i : mirror e * cfc arc x * x = -(x * (mirror e * cfc arc x)) := by
      rw [mul_assoc,k,← mul_assoc,d,neg_mul,mul_assoc]
    have j : mirror e * cfc arc x * (mirror e * cfc arc x) = 1-x*x := by
      rw [← mul_assoc,mul_assoc (mirror e) _ (mirror e),← a,← mul_assoc,mirror_sq he,
        one_mul,arc_sq hx b]
    rw [add_mul,mul_add,mul_add,i,j]
    abel

theorem half_projection (hx : IsSelfAdjoint x) (h : x*x = 1) :
    Projection ((1/2:ℝ) • (1+x)) := by
  constructor
  · show star _ = _
    rw [star_smul,star_trivial,star_add,star_one,hx]
  · rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add x,one_mul,mul_one,h,
      add_comm x (1:M),← two_smul ℝ,smul_smul,smul_smul]
    norm_num

theorem cross_projection (he : Projection e) (hf : Projection f) (h : e*f = 0)
    (hx : IsSelfAdjoint x) (b : ‖x‖ ≤ 1) (a : turn he x = -x) (c : turn hf x = -x) :
    ∃ p : M, Projection p ∧ turn he p = turn hf p ∧ p - turn hf p = x := by
  obtain ⟨i,j⟩ := arc_symmetry he hx b a
  refine ⟨_,half_projection i j,?_,?_⟩
  · simp only [map_smul,map_add,map_one,map_mul,
      a,c,turn_arc he hx a,turn_arc hf hx c,turn_mirror he hf h,
      turn_fixed he (show mirror e * mirror e = mirror e * mirror e from rfl)]
  · rw [map_smul,map_add,map_one,map_add,map_mul,c,turn_arc hf hx c,turn_mirror he hf h,
      ← smul_sub,show 1 + (x + mirror e * cfc arc x) - (1 + (-x + mirror e * cfc arc x)) =
        (2:ℝ) • x by rw [two_smul]; abel,smul_smul]
    norm_num

theorem cross_zero (a : e*x = x) (b : x*e = 0) : x*x = 0 := by
  calc
    _ = x*(e*x) := by rw [a]
    _ = _ := by rw [← mul_assoc,b,zero_mul]

theorem mirror_cross_projection (he : Projection e) (hf : Projection f) (h : e*f = 0)
    (a : e*x = x) (b : x*f = x) (c : ‖x‖ ≤ 1) :
    ∃ p : M, Projection p ∧ turn he p = turn hf p ∧ p - turn hf p = x+star x := by
  have i : x*e = 0 := by rw [← b,mul_assoc,reverse_zero he hf h,mul_zero]
  have j : f*x = 0 := by rw [← a,← mul_assoc,reverse_zero he hf h,zero_mul]
  apply cross_projection he hf h (crossPart x).property (cross_unit (cross_zero a i) c)
    (turn_cross he a i)
  have t := turn_cross hf (x:=star x)
    (by rw [← hf.1,← star_mul,b]) (by rw [← hf.1,← star_mul,j,star_zero])
  rwa [star_star,add_comm] at t

theorem cross_difference (he : Projection e) (hp : Projection p) :
    p-turn he p = (2:ℝ) • (crossPart (e*p*(1-e))).val := by
  change p - mirror e * p * mirror e = (2:ℝ) • (e*p*(1-e)+star (e*p*(1-e)))
  rw [star_mul,star_mul,(cut_compl he).1,hp.1,he.1,two_smul]
  simp only [mirror,sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
  abel

def ReflectionFit (μ : M → ℝ) (F : sa M → ℝ) (u : ℝ) : Prop :=
  ∀ e p : M, ∀ he : Projection e, Projection p →
    ∃ v w : ℝ, |μ p-v| ≤ u ∧ |μ (turn he p)-w| ≤ u ∧
      |F (crossPart (e*p*(1-e)))-(v-w)/2| ≤ 2*u

theorem reflection_cost {μ : M → ℝ} {F : sa M → ℝ} {u : ℝ}
    (fit : ReflectionFit μ F u) (he : Projection e) (hp : Projection p) :
    |(μ p - μ (turn he p))/2 - F (crossPart (e*p*(1-e)))| ≤ 3*u := by
  obtain ⟨v,w,a,b,c⟩ := fit e p he hp
  simp only [abs_le] at a b c ⊢
  constructor <;> linarith

end EMG.Operator
