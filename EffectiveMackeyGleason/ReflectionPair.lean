import EffectiveMackeyGleason.Rectangle
import EffectiveMackeyGleason.MackeyGleason

noncomputable section
namespace EMG.Operator
open Finset
variable {M : Type*} [CStarAlgebra M] {e f x y p q : M}

open Constants

open scoped Classical in
def ambientRead (μ : sa M → ℝ) (p : M) :=
  if hp : IsSelfAdjoint p then μ ⟨p,hp⟩ else 0

variable {w : Model M} {μ : sa M → ℝ} {B ε G u : ℝ}

theorem reflection_pair (fit : PairFits w.spectral μ B ε G) (le : D G * ε ≤ u) :
    ReflectionFit (ambientRead μ) (lift w.spectral μ) u := by
  intro e p he hp
  let a : sa M := ⟨p,hp.1⟩
  let b : sa M := ⟨turn he p,(turn_proj he hp).1⟩
  obtain ⟨W,A,_,_,⟨s,hs,es⟩,⟨t,ht,et⟩,φ,hφ,_,near⟩ :=
    fit a b ((w.proj a).mpr hp) ((w.proj b).mpr (turn_proj he hp))
  have i := hφ s hs
  have j := hφ t ht
  dsimp only at i j
  rw [es] at i
  rw [et] at j
  refine ⟨φ s,φ t,?_,?_,?_⟩
  · rw [ambientRead,dif_pos hp.1]
    exact i.trans le
  · rw [ambientRead,dif_pos (turn_proj he hp).1]
    exact j.trans le
  let z := (1/2:ℝ) • (s-t)
  have eq : z.val = crossPart (e*p*(1-e)) := by
    change (1/2:ℝ) • (s.val-t.val) = _
    rw [es,et,show a-b = (2:ℝ) • crossPart (e*p*(1-e)) from
      Subtype.ext (cross_difference he hp),smul_smul]
    norm_num
  have nz : ‖z.val‖ ≤ 1 := by
    change ‖(1/2:ℝ) • (s.val-t.val)‖ ≤ 1
    rw [es,et,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have h₁ : ‖a‖ ≤ 1 := projection_unit hp
    have h₂ : ‖b‖ ≤ 1 := projection_unit (turn_proj he hp)
    linarith [norm_sub_le a b]
  have hu := (abs_nonneg _).trans i
  have k := (near z).trans (mul_le_of_le_one_right (by linarith) nz)
  rw [eq,show φ z = (φ s - φ t)/2 by
    unfold z; rw [map_smul,map_sub,smul_eq_mul]; ring] at k
  exact k.trans (by linarith)

theorem reflection_lift (fit : PairFits w.spectral μ B ε G) (hg : 0 ≤ G) (hε : 0 ≤ ε) :
    ReflectionFit (ambientRead μ) (lift w.spectral μ) (c G*ε) := by
  apply reflection_pair fit
  apply mul_le_mul_of_nonneg_right _ hε
  unfold c K
  linarith [boot_pos hg]

def shifted (he : Projection e) (z : sa M) : sa M :=
  (1/4:ℝ) • ((⟨e,he.1⟩ : sa M) + z)

theorem shift_unit (he : Projection e) (z : sa M) (hz : ‖z‖ ≤ 1) :
    ‖shifted he z‖ ≤ 1/2 := by
  unfold shifted
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  have l : ‖(⟨e,he.1⟩ : sa M)‖ ≤ 1 := projection_unit he
  linarith [norm_add_le (⟨e,he.1⟩ : sa M) z]

def shiftRoot (t : ℝ) := Real.sqrt (1+t)/2

theorem shift_root_sq (hx : IsSelfAdjoint x) (b : ‖x‖ ≤ 1) :
    cfc shiftRoot x * cfc shiftRoot x = (1/4:ℝ) • (1+x) := by
  nontriviality M
  have hc : Continuous shiftRoot := by unfold shiftRoot; fun_prop
  rw [← cfc_mul _ _ _ hc.continuousOn hc.continuousOn]
  have eq : Set.EqOn (fun t => shiftRoot t * shiftRoot t)
      (fun t : ℝ => (1/4)*(1+t)) (spectrum ℝ x) := by
    intro t ht
    have l := (spectrum.norm_le_norm_of_mem ht).trans b
    rw [Real.norm_eq_abs,abs_le] at l
    unfold shiftRoot
    nlinarith [Real.mul_self_sqrt (show 0 ≤ 1+t by linarith)]
  rw [cfc_congr eq,cfc_mul (fun _ : ℝ => 1/4) (fun t => 1+t),cfc_const _ x hx,
    cfc_add x (fun _ : ℝ => 1) (fun t => t),cfc_const_one ℝ x hx,cfc_id' ℝ x hx,
    ← Algebra.smul_def]

theorem fixed_root (he : Projection e) (hx : IsSelfAdjoint x) (l : e*x = x) :
    e*cfc shiftRoot x = cfc shiftRoot x*e := by
  have r := congrArg star l
  rw [star_mul,hx,he.1] at r
  have eq : turn he x = x := by
    apply turn_fixed
    rw [mirror,sub_mul,sub_mul,mul_sub,mul_sub,one_mul,mul_one,l,r]
  have c : Continuous (turn he) := by change Continuous (fun z => mirror e * z * mirror e); fun_prop
  have hc : Continuous shiftRoot := by unfold shiftRoot; fun_prop
  have m : turn he (cfc shiftRoot x) = cfc shiftRoot x := by
    rw [StarAlgHom.map_cfc _ _ _ hc.continuousOn c hx (hx.map _),eq]
  have k := mirror_fix he m
  rw [mirror,sub_mul,sub_mul,mul_sub,mul_sub,one_mul,mul_one] at k
  have d : (2:ℝ) • (e*cfc shiftRoot x - cfc shiftRoot x*e) = 0 := by
    rw [two_smul]
    calc
      _ = (cfc shiftRoot x - cfc shiftRoot x*e - cfc shiftRoot x*e) -
          (cfc shiftRoot x - e*cfc shiftRoot x - e*cfc shiftRoot x) := by abel
      _ = 0 := by rw [k,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left (by norm_num))

theorem shift_factor (he : Projection e) (z : sa M) (l : e*z.val = z.val) (b : ‖z‖ ≤ 1) :
    ∃ s : M, e*s = s ∧ s*e = s ∧ s*star s = (shifted he z).val := by
  have hz : IsSelfAdjoint z.val := z.property
  have k := fixed_root he hz l
  let a := cfc shiftRoot z.val
  have ha : IsSelfAdjoint a := cfc_predicate _ _
  refine ⟨e*a,by rw [← mul_assoc,he.2],?_,?_⟩
  · rw [mul_assoc,← k,← mul_assoc,he.2]
  · change e*a*star (e*a) = (1/4:ℝ) • (e+z.val)
    rw [star_mul,ha,he.1,← mul_assoc,mul_assoc e,shift_root_sq hz b,
      mul_smul_comm,smul_mul_assoc,mul_add,mul_one,l,add_mul,he.2]
    have t := congrArg star l
    rw [star_mul,hz,he.1] at t
    rw [t]

theorem swap_symmetry (he : Projection e) (l : e*x = x) (r : x*e = 0) (b : ‖x‖ ≤ 1) :
    ∃ s : M, IsSelfAdjoint s ∧ s*s = 1 ∧ e*s*(1-e) = x := by
  have m := turn_cross he l r
  have h : IsSelfAdjoint (x+star x) := (crossPart x).property
  obtain ⟨i,j⟩ := arc_symmetry he h (cross_unit (cross_zero l r) b) m
  refine ⟨_,i,j,?_⟩
  have k := mirror_fix he (turn_arc he h m)
  have a : e*mirror e = -e := by rw [mirror,mul_sub,mul_sub,mul_one,he.2]; abel
  have c : mirror e*(1-e) = 1-e := by
    simp only [mirror,sub_mul,mul_sub,mul_one,one_mul,he.2]; abel
  let d := cfc arc (x+star x)
  have z : e*d*(1-e) = 0 := by
    have t : -(e*d*(1-e)) = e*d*(1-e) := by
      rw [← neg_mul,← neg_mul,← a,mul_assoc e (mirror e),k,← mul_assoc e d,
        mul_assoc _ (mirror e),c]
    have w : (2:ℝ) • (e*d*(1-e)) = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact t
    exact (smul_eq_zero.mp w).resolve_left (by norm_num)
  have t := congrArg star r
  rw [star_mul,he.1,star_zero] at t
  rw [mul_add,mul_add,l,t,add_zero,← mul_assoc e (mirror e),a,neg_mul,add_mul,
    neg_mul,z,neg_zero,add_zero,mul_sub,mul_one,r,sub_zero]

theorem range_projection (he : Projection e) (i : star x*x = e) :
    Projection (x*star x) := by
  have z : star (x*e-x)*(x*e-x) = 0 := by
    rw [star_sub,star_mul,he.1,sub_mul,mul_sub,mul_sub,← mul_assoc _ x e,
      mul_assoc e (star x),i,he.2,he.2,← mul_assoc,i,he.2,sub_self]
  have t := CStarRing.norm_star_mul_self (x:=x*e-x)
  rw [z,norm_zero] at t
  have k := sub_eq_zero.mp (norm_eq_zero.mp (show ‖x*e-x‖ = 0 by nlinarith))
  exact ⟨IsSelfAdjoint.mul_star_self _,by rw [← mul_assoc,mul_assoc x (star x),i,k]⟩

theorem orthogonal_lifts (he : Projection e) (z t : sa M)
    (l : e*z.val = z.val) (r : e*t.val = t.val) (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (i : star x*x = e) (j : star y*y = e) (a : e*x = 0) (b : e*y = 0) (m : star x*y = 0) :
    ∃ p q : M, Projection p ∧ Projection q ∧ p*q = 0 ∧ e*p*e = (shifted he z).val ∧
      e*q*e = (shifted he t).val := by
  obtain ⟨s,es,se,ss⟩ := shift_factor he z l hz
  obtain ⟨v,ev,ve,vv⟩ := shift_factor he t r ht
  let u := s*star x + v*star y
  have k := congrArg star m
  rw [star_mul,star_star,star_zero] at k
  have ux : u*x = s := by unfold u; rw [add_mul,mul_assoc,mul_assoc v,i,k,se,mul_zero,add_zero]
  have uy : u*y = v := by unfold u; rw [add_mul,mul_assoc,mul_assoc v,j,m,ve,mul_zero,zero_add]
  have eu : e*u = u := by unfold u; rw [mul_add,← mul_assoc,← mul_assoc e v,es,ev]
  have ue : u*e = 0 := by
    have c := congrArg star a
    have d := congrArg star b
    rw [star_mul,he.1,star_zero] at c d
    unfold u
    rw [add_mul,mul_assoc,mul_assoc v,c,d,mul_zero,mul_zero,add_zero]
  have uu : u*star u = (shifted he z).val + (shifted he t).val := by
    change u*star (s*star x + v*star y) = _
    rw [star_add,star_mul,star_mul,star_star,star_star,mul_add,← mul_assoc,← mul_assoc u y,
      ux,uy,ss,vv]
  have nu : ‖u‖ ≤ 1 := by
    have g := CStarRing.norm_self_mul_star (x:=u)
    rw [uu] at g
    have h₁ : ‖(shifted he z).val‖ ≤ 1/2 := shift_unit he z hz
    have h₂ : ‖(shifted he t).val‖ ≤ 1/2 := shift_unit he t ht
    nlinarith [norm_add_le (shifted he z).val (shifted he t).val]
  obtain ⟨d,hd,dd,h⟩ := swap_symmetry he eu ue nu
  have prod (f g : M) : star (d*f)*(d*g) = star f*g := by
    rw [star_mul,hd,mul_assoc,← mul_assoc d,dd,one_mul]
  have block (f : M) (hf : e*f = 0) :
      e*(d*f*star (d*f))*e = u*f*star (u*f) := by
    have eq : u*f = e*(d*f) := by rw [← h,mul_assoc,sub_mul,one_mul,hf,sub_zero,mul_assoc]
    rw [eq,star_mul e,he.1]
    simp only [mul_assoc]
  refine ⟨_,_,range_projection he ((prod x x).trans i),range_projection he ((prod y y).trans j),
    ?_,?_,?_⟩
  · rw [← mul_assoc,mul_assoc _ (star (d*x)),prod,m,mul_zero,zero_mul]
  · rw [block x a,ux,ss]
  · rw [block y b,uy,vv]

def asSA (hp : Projection p) : sa M := ⟨p,hp.1⟩

theorem diagonal_sum (he : Projection e) (hp : Projection p) :
    asSA hp + asSA (turn_proj he hp) =
      (2:ℝ) • (cornerMap he (asSA hp) + cornerMap (cut_compl he) (asSA hp)) := by
  apply Subtype.ext
  change p + mirror e * p * mirror e = (2:ℝ) • (e*p*e + (1-e)*p*(1-e))
  rw [two_smul]
  simp only [mirror,sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
  abel

theorem pair_average (fit : PairFits w.spectral μ B ε G) (he : Projection e) (hp : Projection p) :
    |(μ (asSA hp)+μ (asSA (turn_proj he hp)))/2 -
      (lift w.spectral μ (cornerMap he (asSA hp)) +
       lift w.spectral μ (cornerMap (cut_compl he) (asSA hp)))| ≤ 5*(D G*ε) := by
  obtain ⟨W,A,⟨ρ,mem⟩,pr,_,_,φ,hφ,_,near⟩ :=
    fit (asSA he) (asSA hp) ((w.proj _).mpr he) ((w.proj _).mpr hp)
  let a := cornerMap he (asSA hp)
  let b := cornerMap (cut_compl he) (asSA hp)
  have ma : a ∈ W := by
    apply (mem _).mpr
    intro U i j
    change Commute U (ρ.action (e*p*e))
    simp only [map_mul]
    exact (i.mul_right j).mul_right i
  have mb : b ∈ W := by
    apply (mem _).mpr
    intro U i j
    change Commute U (ρ.action ((1-e)*p*(1-e)))
    simp only [map_mul,map_sub,map_one]
    have k : Commute U (1-ρ.action e) := (Commute.one_right U).sub_right i
    exact (k.mul_right j).mul_right k
  have mp : asSA hp ∈ W := (mem _).mpr (fun _ _ j => j)
  have mq : asSA (turn_proj he hp) ∈ W := by
    rw [← add_sub_cancel_left (asSA hp) (asSA (turn_proj he hp)),diagonal_sum]
    exact W.sub_mem (W.smul_mem _ (W.add_mem ma mb)) mp
  obtain ⟨ψ,ext,_⟩ := Real.exists_extension_norm_eq W φ
  have est {q : M} (hq : Projection q) (m : asSA hq ∈ W) :
      |μ (asSA hq) - ψ (asSA hq)| ≤ D G*ε := by
    let t : W := ⟨asSA hq,m⟩
    have k := hφ t ((pr t).mpr ((w.proj _).mpr hq))
    rw [← ext] at k
    exact k
  have i := est hp mp
  have j := est (turn_proj he hp) mq
  have u := (abs_nonneg _).trans i
  have z {q : M} (hq : Projection q) (m : cornerMap hq (asSA hp) ∈ W) :
      |lift w.spectral μ (cornerMap hq (asSA hp)) - ψ (cornerMap hq (asSA hp))| ≤ 2*(D G*ε) := by
    let t : W := ⟨_,m⟩
    have l : ‖t.val‖ ≤ 1 := (norm_cut hq _).trans ((cut_norm hq p).trans (projection_unit hp))
    have k := (near t).trans (mul_le_of_le_one_right (by linarith) l)
    rw [← ext] at k
    exact k
  have l := z he ma
  have r := z (cut_compl he) mb
  have s := congrArg ψ (diagonal_sum he hp)
  rw [map_add,map_smul,map_add,smul_eq_mul] at s
  simp only [abs_le] at i j l r ⊢
  constructor <;> linarith

def diagonalAverage (μ : sa M → ℝ) (he : Projection e) (hp : Projection p) :=
  (μ (asSA hp)+μ (asSA (turn_proj he hp)))/2

theorem average_sum (d : Data w.spectral μ B ε) (he : Projection e)
    (hp : Projection p) (hq : Projection q) (o : p*q = 0) :
    |diagonalAverage μ he (add_cut hp hq o) - diagonalAverage μ he hp -
      diagonalAverage μ he hq| ≤ ε := by
  have i := d.add (asSA hp) (asSA hq) ((w.proj _).mpr hp) ((w.proj _).mpr hq)
    ((w.orth _ _).mpr o)
  have k : turn he p * turn he q = 0 := by rw [← map_mul,o,map_zero]
  have j := d.add (asSA (turn_proj he hp)) (asSA (turn_proj he hq))
    ((w.proj _).mpr (turn_proj he hp)) ((w.proj _).mpr (turn_proj he hq))
    ((w.orth _ _).mpr k)
  have l : asSA (turn_proj he (add_cut hp hq o)) =
      asSA (turn_proj he hp) + asSA (turn_proj he hq) := Subtype.ext (map_add (turn he) p q)
  simp only [diagonalAverage,l,show asSA (add_cut hp hq o) = asSA hp + asSA hq from rfl,
    defect,abs_le] at i j ⊢
  constructor <;> linarith

theorem balanced_test {x y z a b t s r : ℝ} (hε : 0 ≤ ε)
    (i : |x-a| ≤ 5*(D G*ε)) (j : |y-b| ≤ 5*(D G*ε)) (k : |z-t| ≤ 5*(D G*ε))
    (l : |z-x-y| ≤ ε) (eq : t-a-b = s+r) : CornerTest s r (c G*ε) := by
  refine ⟨(9*x+a)/10,(9*y+b)/10,(9*z+t)/10,a,b,t,?_,?_,?_,?_,eq⟩
  all_goals
    simp only [abs_le,c,K,D] at i j k l ⊢
    constructor <;> linarith

theorem pair_corner_test (d : Data w.spectral μ B ε) (fit : PairFits w.spectral μ B ε G)
    (he : Projection e) (hp : Projection p) (hq : Projection q) (o : p*q = 0) :
    CornerTest (defect (lift w.spectral μ) (cornerMap he (asSA hp)) (cornerMap he (asSA hq)))
      (defect (lift w.spectral μ) (cornerMap (cut_compl he) (asSA hp))
        (cornerMap (cut_compl he) (asSA hq))) (c G*ε) := by
  apply balanced_test d.error_nonneg (pair_average fit he hp) (pair_average fit he hq)
    (pair_average fit he (add_cut hp hq o)) (average_sum d he hp hq o)
  rw [show asSA (add_cut hp hq o) = asSA hp + asSA hq from rfl,map_add,map_add]
  unfold defect
  ring

def CommutingCost (F : sa M → ℝ) (u : ℝ) : Prop :=
  ∀ a b : sa M, Commute a.val b.val → |defect F a b| ≤ 8*u * max ‖a‖ ‖b‖

theorem shift_cost {F : sa M → ℝ} (h : Homog F) (hu : 0 ≤ u) (comm : CommutingCost F u)
    (he : Projection e) (z t : sa M) (l : e*z.val = z.val) (r : e*t.val = t.val)
    (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    |defect F (shifted he z) (shifted he t) - defect F z t / 4| ≤ 8*u := by
  have k (x : sa M) (hx : e*x.val = x.val) : Commute e x.val := by
    have b := congrArg star hx
    have a : IsSelfAdjoint x.val := x.property
    rw [star_mul,a,he.1] at b
    exact hx.trans b.symm
  have a : ‖asSA he‖ ≤ 1 := projection_unit he
  have m := (comm (asSA he) z (k z l)).trans
    (mul_le_of_le_one_right (by positivity) (max_le a hz))
  have n := (comm (asSA he) t (k t r)).trans
    (mul_le_of_le_one_right (by positivity) (max_le a ht))
  have cc : Commute ((asSA he + asSA he).val) (z+t).val :=
    ((k z l).add_right (k t r)).add_left ((k z l).add_right (k t r))
  have o := (comm _ _ cc).trans (mul_le_mul_of_nonneg_left
    (max_le ((norm_add_le _ _).trans (add_le_add a a))
      ((norm_add_le _ _).trans (add_le_add hz ht))) (by positivity))
  have dbl : F (asSA he + asSA he) = 2*F (asSA he) := by rw [← two_smul ℝ,h]
  change |defect F ((1/4:ℝ) • (asSA he + z)) ((1/4:ℝ) • (asSA he + t)) - _| ≤ _
  rw [defect,← smul_add,add_add_add_comm,h,h,h]
  simp only [defect,abs_le] at m n o ⊢
  constructor <;> linarith

end EMG.Operator
