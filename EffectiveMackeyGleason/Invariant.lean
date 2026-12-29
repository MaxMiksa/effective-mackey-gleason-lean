import EffectiveMackeyGleason.RealSlice
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
namespace EMG.Invariant
open Real Poles Set Topology MeasureTheory Measure

variable {X : Type*} [MetricSpace X]

structure Space (X : Type*) [MetricSpace X] where
  L : X → X → ℝ
  unit : ∀ x y, L x y = 1 ↔ x = y
  cont : Continuous (Function.uncurry L)

def geometry (P : Plane X) : Space X := ⟨P.L,P.unit,P.cont⟩

local instance : Coe (Plane X) (Space X) := ⟨geometry⟩

def motions (P : Space X) (s : Set X) : Subgroup (Equiv.Perm X) where
  carrier := {g | (∀ x y, P.L (g x) (g y) = P.L x y) ∧ ∀ x ∈ s, g x = x}
  one_mem' := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,fa⟩ ⟨hb,fb⟩
    exact ⟨fun x y => (ha _ _).trans (hb x y),fun x hx =>
      (congrArg a (fb x hx)).trans (fa x hx)⟩
  inv_mem' := by
    rintro a ⟨ha,fa⟩
    constructor
    · intro x y
      simpa using (ha (a.symm x) (a.symm y)).symm
    · intro x hx
      exact a.symm_apply_eq.mpr (fa x hx).symm

def Motion (P : Space X) (s : Set X) := ↥(motions P s)

variable {P : Space X} {s : Set X}

instance : Group (Motion P s) := by unfold Motion; infer_instance

def act (g : Motion P s) : X → X := (show ↥(motions P s) from g).val

theorem preserve (g : Motion P s) (x y : X) : P.L (act g x) (act g y) = P.L x y :=
  (show ↥(motions P s) from g).property.1 x y

theorem fixed (g : Motion P s) (x : X) (hx : x ∈ s) : act g x = x :=
  (show ↥(motions P s) from g).property.2 x hx

theorem compose (g h : Motion P s) (x : X) : act (g*h) x = act g (act h x) := rfl

theorem adjoint (g : Motion P s) (x y : X) : P.L (act g x) y = P.L x (act g⁻¹ y) := by
  have i : act g (act g⁻¹ y) = y := by rw [← compose,mul_inv_cancel]; rfl
  exact (congrArg (P.L (act g x)) i.symm).trans (preserve g x _)

def embed (g : Motion P s) := (act g,act g⁻¹)

instance : TopologicalSpace (Motion P s) := TopologicalSpace.induced embed inferInstance

theorem inducing : IsInducing (embed (P := P) (s := s)) := ⟨rfl⟩

instance : T2Space (Motion P s) := by
  apply IsEmbedding.t2Space (f := embed)
  refine ⟨inducing,?_⟩
  intro a b h
  apply Subtype.ext
  exact Equiv.ext (fun x => congrFun (congrArg Prod.fst h) x)

theorem closed_range (P : Space X) (s : Set X) :
    IsClosed (range (embed (P := P) (s := s))) := by
  let S : Set ((X → X) × (X → X)) := {u |
    (∀ x y, P.L (u.1 x) (u.1 y) = P.L x y) ∧
    (∀ x y, P.L (u.2 x) (u.2 y) = P.L x y) ∧
    (∀ x y, P.L (u.1 x) y = P.L x (u.2 y)) ∧ ∀ x ∈ s, u.1 x = x}
  have eq : range (embed (P := P) (s := s)) = S := by
    ext u
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨preserve g,preserve g⁻¹,adjoint g,fixed g⟩
    · rintro ⟨a,b,c,d⟩
      have left (x) : u.2 (u.1 x) = x :=
        ((P.unit _ _).mp ((c x (u.1 x)).symm.trans ((P.unit _ _).mpr rfl))).symm
      have right (x) : u.1 (u.2 x) = x :=
        (P.unit _ _).mp ((c (u.2 x) x).trans ((P.unit _ _).mpr rfl))
      exact ⟨(⟨⟨u.1,u.2,left,right⟩,a,d⟩ : ↥(motions P s)),rfl⟩
  rw [eq]
  have l (x : X) : Continuous (fun u : (X → X) × (X → X) => u.1 x) :=
    (continuous_apply x).comp continuous_fst
  have r (x : X) : Continuous (fun u : (X → X) × (X → X) => u.2 x) :=
    (continuous_apply x).comp continuous_snd
  simp only [S,setOf_and,setOf_forall]
  exact (isClosed_iInter (fun x => isClosed_iInter (fun y =>
    isClosed_eq (P.cont.comp ((l x).prodMk (l y))) continuous_const))).inter
      ((isClosed_iInter (fun x => isClosed_iInter (fun y =>
        isClosed_eq (P.cont.comp ((r x).prodMk (r y))) continuous_const))).inter
        ((isClosed_iInter (fun x => isClosed_iInter (fun y =>
          isClosed_eq (P.cont.comp ((l x).prodMk continuous_const))
            (P.cont.comp (continuous_const.prodMk (r y)))))).inter
          (isClosed_iInter (fun x => isClosed_iInter (fun _ =>
            isClosed_eq (l x) continuous_const)))))

variable [CompactSpace X]

instance : CompactSpace (Motion P s) := by
  constructor
  rw [inducing.isCompact_iff,image_univ]
  exact (closed_range P s).isCompact

omit [CompactSpace X] in
theorem eval_const (x : X) : Continuous (fun g : Motion P s => act g x) :=
  (continuous_apply x).comp inducing.continuous.fst

instance : ContinuousInv (Motion P s) := by
  constructor
  apply inducing.continuous_iff.mpr
  simpa only [Function.comp_def,embed,inv_inv,Prod.snd,Prod.fst] using
    (inducing (P := P) (s := s)).continuous.snd.prodMk inducing.continuous.fst


theorem eval : Continuous (fun w : Motion P s × X => act w.1 w.2) := by
  rw [continuous_iff_isClosed]
  intro t ht
  let S := {w : (Motion P s × X) × X | w.2 ∈ t ∧
    ∀ y, P.L w.2 (act w.1.1 y) = P.L w.1.2 y}
  have eq : (fun w : Motion P s × X => act w.1 w.2) ⁻¹' t = Prod.fst '' S := by
    ext w
    constructor
    · intro h
      exact ⟨(w,act w.1 w.2),⟨h,preserve w.1 w.2⟩,rfl⟩
    · rintro ⟨⟨u,x⟩,⟨h,k⟩,rfl⟩
      have e : x = act u.1 u.2 := (P.unit _ _).mp ((k u.2).trans ((P.unit _ _).mpr rfl))
      change act u.1 u.2 ∈ t
      rw [← e]; exact h
  rw [eq]
  apply isClosedMap_fst_of_compactSpace
  simp only [S,setOf_and,setOf_forall]
  exact (ht.preimage continuous_snd).inter (isClosed_iInter (fun y =>
    isClosed_eq (P.cont.comp (continuous_snd.prodMk ((eval_const y).comp continuous_fst.fst)))
      (P.cont.comp (continuous_fst.snd.prodMk continuous_const))))

instance : IsTopologicalGroup (Motion P s) where
  continuous_mul := by
    apply inducing.continuous_iff.mpr
    simp only [Function.comp_def,embed,mul_inv_rev]
    apply Continuous.prodMk
    · apply continuous_pi
      intro x
      exact eval.comp (continuous_fst.prodMk ((eval_const x).comp continuous_snd))
    · apply continuous_pi
      intro x
      exact eval.comp (continuous_snd.inv.prodMk ((eval_const x).comp continuous_fst.inv))

omit [CompactSpace X] in
theorem shift (P : Plane X) (p x y : X) (e : P.L p x = P.L p y) :
    ∃ g : Motion P {p}, act g x = y := by
  obtain ⟨β,_,hy⟩ := P.cover p x y
  choose θ _ ht using P.cover p x
  let F := fun z => P.pol p x (P.L p z) (θ z+β)
  have rep (t a : ℝ) (i : t ∈ Icc (0:ℝ) 1) :
      F (P.pol p x t a) = P.pol p x t (a+β) := by
    let z := P.pol p x t a
    apply (P.unit _ _).mp
    change P.L (P.pol p x (P.L p z) (θ z+β)) _ = _
    rw [P.law _ _ _ _ _ _ (P.range _ _) i,add_sub_add_right_eq_sub]
    exact (P.law _ _ _ _ _ _ (P.range _ _) i).symm.trans
      (by rw [ht]; exact (P.unit _ _).mpr rfl)
  have iso (u v) : P.L (F u) (F v) = P.L u v := by
    unfold F
    rw [P.law _ _ _ _ _ _ (P.range _ _) (P.range _ _),add_sub_add_right_eq_sub]
    exact (P.law p x _ _ (θ u) (θ v) (P.range p u) (P.range p v)).symm.trans
      (by rw [ht,ht])
  have inj : Function.Injective F := by
    intro u v h
    exact (P.unit _ _).mp ((iso u v).symm.trans ((P.unit _ _).mpr h))
  have sur : Function.Surjective F := by
    intro z
    refine ⟨P.pol p x (P.L p z) (θ z-β),?_⟩
    rw [rep _ _ (P.range _ _),sub_add_cancel,ht]
  have fix : F p = p := ((P.unit _ _).mp
    ((P.height _ _ _ _ (P.range p p)).trans ((P.unit _ _).mpr rfl))).symm
  refine ⟨(⟨Equiv.ofBijective F ⟨inj,sur⟩,iso,?_⟩ : ↥(motions P {p})),?_⟩
  · rintro _ rfl
    exact fix
  · change F x = y
    have k := rep _ 0 (P.range p x)
    rw [P.start,zero_add,e,hy] at k
    exact k

omit [CompactSpace X] in
theorem transitive (P : Plane X) (x y : X) : ∃ g : Motion P ∅, act g x = y := by
  obtain ⟨p,i,j⟩ := normal P x y
  obtain ⟨g,h⟩ := shift P p x y (by rw [P.symm p x,P.symm p y,i,j])
  exact ⟨(⟨(show ↥(motions P {p}) from g).val,preserve g,by simp⟩ :
    ↥(motions (geometry P) ∅)),h⟩

instance : MeasurableSpace (Motion P s) := borel _
instance : BorelSpace (Motion P s) := ⟨rfl⟩

def prob (P : Space X) (s : Set X) : Measure (Motion P s) :=
  haarMeasure ⟨⟨univ,isCompact_univ⟩,by simp⟩

instance : IsProbabilityMeasure (prob P s) :=
  ⟨haarMeasure_self (K₀ := ⟨⟨univ,isCompact_univ⟩,by simp⟩)⟩

instance : IsMulLeftInvariant (prob P s) := by unfold prob; infer_instance


theorem reverse_integral {f : Motion P s → ℝ} (hf : Continuous f) :
    (∫ g, f g⁻¹ ∂prob P s) = ∫ g, f g ∂prob P s := by
  let F := fun x y : Motion P s => f (y⁻¹*x)
  have ct : Continuous (Function.uncurry F) :=
    hf.comp (continuous_snd.inv.mul continuous_fst)
  have k (x) : (∫ y, F x y ∂prob P s) = ∫ y, f y⁻¹ ∂prob P s := by
    rw [← integral_mul_left_eq_self (μ := prob P s) (F x) x]
    simp [F]
  have j (y) : (∫ x, F x y ∂prob P s) = ∫ x, f x ∂prob P s :=
    integral_mul_left_eq_self f y⁻¹
  have e := integral_integral_swap_of_hasCompactSupport
    (μ := prob P s) (ν := prob P s) ct (.of_compactSpace _)
  simp_rw [k,j] at e
  simpa using e

theorem right_integral {f : Motion P s → ℝ} (hf : Continuous f) (h : Motion P s) :
    (∫ g, f (g*h) ∂prob P s) = ∫ g, f g ∂prob P s := by
  rw [← reverse_integral (f := fun g => f (g*h)) (hf.comp (continuous_id.mul continuous_const) :
    Continuous (fun g => f (g*h))),← reverse_integral hf,
    ← integral_mul_left_eq_self (μ := prob P s) (fun g => f g⁻¹) h⁻¹]
  simp

theorem extension_integrable (P : Space X) (s : Set X) :
    ∃ J : (Motion P s → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f (prob P s) → J f = ∫ g, f g ∂prob P s := by
  let V : Submodule ℝ (Motion P s → ℝ) :=
    { carrier := {f | Integrable f (prob P s)}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun {f g} hf hg => (show Integrable f (prob P s) from hf).add hg
      smul_mem' := fun c f hf => (show Integrable f (prob P s) from hf).const_mul c }
  have int (f : V) : Integrable f.val (prob P s) := f.property
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ g, f.val g ∂prob P s
      map_add' := fun a b => integral_add (int a) (int b)
      map_smul' := fun c f => integral_const_mul c f.val }
  obtain ⟨J,h⟩ := L.exists_extend
  exact ⟨J,fun f hf => DFunLike.congr_fun h (⟨f,hf⟩ : V)⟩

theorem extension (P : Space X) (s : Set X) :
    ∃ J : (Motion P s → ℝ) →ₗ[ℝ] ℝ, ∀ f, Continuous f → J f = ∫ g, f g ∂prob P s :=
  ⟨(extension_integrable P s).choose,fun f hf => (extension_integrable P s).choose_spec f
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))⟩

def J (P : Space X) (s : Set X) := (extension_integrable P s).choose

theorem integral_eq_of_int {f : Motion P s → ℝ} (hf : Integrable f (prob P s)) :
    J P s f = ∫ g, f g ∂prob P s := (extension_integrable P s).choose_spec f hf

theorem integral_eq {f : Motion P s → ℝ} (hf : Continuous f) :
    J P s f = ∫ g, f g ∂prob P s :=
  integral_eq_of_int (hf.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem const (P : Space X) (s : Set X) (a : ℝ) : J P s (fun _ => a) = a := by
  rw [integral_eq continuous_const]; simp

theorem positive {f : Motion P s → ℝ} (hf : Continuous f) (h : ∀ g, 0 ≤ f g) :
    0 ≤ J P s f := by
  rw [integral_eq hf]
  exact integral_nonneg h

theorem bounded {f : Motion P s → ℝ} (hf : Continuous f) {R : ℝ} (h : ∀ g, |f g| ≤ R) :
    |J P s f| ≤ R := by
  have a := positive (continuous_const.add hf : Continuous (fun g => R + f g))
    (fun g => by linarith [(abs_le.mp (h g)).1])
  have b := positive (continuous_const.sub hf : Continuous (fun g => R - f g))
    (fun g => by linarith [(abs_le.mp (h g)).2])
  change 0 ≤ J P s ((fun _ => R) + f) at a
  change 0 ≤ J P s ((fun _ => R) - f) at b
  rw [map_add,const] at a
  rw [map_sub,const] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def mean (P : Space X) (s : Set X) (x : X) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := J P s (fun g => f (act g x))
  map_add' f h := map_add (J P s) (fun g => f (act g x)) (fun g => h (act g x))
  map_smul' c f := map_smul (J P s) c (fun g => f (act g x))

variable {f : X → ℝ} {x y : X}

theorem orbit (hf : Continuous f) (g : Motion P s) (x : X) :
    mean P s (act g x) f = mean P s x f := by
  change J P s (fun h => f (act h (act g x))) = J P s (fun h => f (act h x))
  rw [integral_eq (f := fun h : Motion P s => f (act h (act g x))) (hf.comp (eval_const _)),
    integral_eq (f := fun h : Motion P s => f (act h x)) (hf.comp (eval_const _))]
  exact right_integral (hf.comp (eval_const x)) g

theorem independent (P : Plane X) (hf : Continuous f) (x y : X) :
    mean P ∅ x f = mean P ∅ y f := by
  obtain ⟨g,rfl⟩ := transitive P x y
  exact (orbit hf g x).symm

theorem invariant (hf : Continuous f) (g : Motion P s) (x : X) :
    mean P ∅ x (fun z => f (act g z)) = mean P ∅ x f := by
  let u : Motion P ∅ := (⟨(show ↥(motions P s) from g).val,preserve g,by simp⟩ :
    ↥(motions P ∅))
  have c : Continuous (fun h : Motion P ∅ => f (act h x)) := hf.comp (eval_const x)
  change J P ∅ (fun h => f (act (u*h) x)) = J P ∅ (fun h => f (act h x))
  rw [integral_eq (f := fun h => f (act (u*h) x)) (c.comp (continuous_const.mul continuous_id)),integral_eq c]
  exact integral_mul_left_eq_self (fun h => f (act h x)) u


omit [CompactSpace X] in
theorem row (P : Space X) (x : X) : Continuous (P.L x) :=
  P.cont.comp (continuous_const.prodMk continuous_id)

theorem uniform (P : Plane X) (r x y : X) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    mean P ∅ r (fun z => φ (P.L x z)) = mean P ∅ r (fun z => φ (P.L y z)) := by
  obtain ⟨g,rfl⟩ := transitive P x y
  have ct : Continuous (fun z => φ (P.L (act g x) z)) := hφ.comp (row P (act g x))
  rw [← invariant ct g r]
  rw [show (fun z => φ (P.L (act g x) (act g z))) = (fun z => φ (P.L x z)) by
    funext z; exact congrArg φ (preserve g x z)]

theorem normalize (P : Space X) (r : X) (a : ℝ) : mean P ∅ r (fun _ => a) = a :=
  const P ∅ a

theorem second (P : Plane X) (r x : X) : mean P ∅ r (P.L x) = 1/3 := by
  obtain ⟨y,z,_,b,_⟩ := meridian P x x
  have e : P.L x + P.L y + P.L z = fun _ => 1 := by
    funext w
    simp only [Pi.add_apply]
    rw [P.symm x w,P.symm y w,P.symm z w]
    exact P.parseval b w
  have k := congrArg (mean P ∅ r) e
  rw [map_add,map_add,normalize] at k
  have eq (a) : mean P ∅ r (P.L a) = mean P ∅ r (P.L x) := uniform P r a x continuous_id
  linarith [eq y,eq z]

omit [CompactSpace X] in
theorem diagonal_algebra (a b : ℝ) :
    2*((√(1/2)*a+√(1/2)*b)^4+(√(1/2)*a-√(1/2)*b)^4) =
      (a^2)^2+(b^2)^2+6*a^2*b^2 := by
  rw [← mul_add,← mul_sub,mul_pow,mul_pow,show (√(1/2))^4 = (1/2:ℝ)^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]]
  ring

variable {D : Plane X}

omit [CompactSpace X] in
theorem diagonal (h : D.L x y = 0) :
    ∃ u v, ∀ z, 2*(D.L u z ^ 2 + D.L v z ^ 2) =
      D.L x z ^ 2 + D.L y z ^ 2 + 6*D.L x z*D.L y z := by
  have i : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  refine ⟨D.pol x y (1/2) 0,D.pol x y (1/2) π,?_⟩
  intro z
  obtain ⟨θ,_,e⟩ := D.cover x y z
  have k (t α : ℝ) (j : t ∈ Icc (0:ℝ) 1) :
      D.L (D.pol x y t α) z =
        (√t * √(D.L x z) + √(1-t) * √(1-D.L x z) * cos (θ-α))^2 :=
    (congrArg (D.L (D.pol x y t α)) e.symm).trans (D.law _ _ _ _ _ _ j (D.range _ _))
  have l := k _ 0 (D.range x y)
  rw [D.start,h] at l
  simp only [sqrt_zero,zero_mul,sub_zero,sqrt_one,one_mul,zero_add] at l
  rw [l,k _ _ i,k _ _ i,cos_sub_pi,sub_zero,show (1:ℝ)-1/2 = 1/2 by norm_num]
  have j := diagonal_algebra (√(D.L x z)) (√(1-D.L x z)*cos θ)
  rw [sq_sqrt (D.range x z).1] at j
  linarith only [j]

theorem mixed (r : X) (h : D.L x y = 0) :
    3*mean D ∅ r (D.L x * D.L y) = mean D ∅ r ((D.L x)^2) := by
  obtain ⟨u,v,k⟩ := diagonal h
  have e : (2:ℝ) • ((D.L u)^2+(D.L v)^2) =
      (D.L x)^2+(D.L y)^2+(6:ℝ) • (D.L x * D.L y) := by
    funext z
    simp only [Pi.smul_apply,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
    linarith [k z]
  have a := congrArg (mean D ∅ r) e
  simp only [map_add,map_smul,smul_eq_mul] at a
  have eq (w) : mean D ∅ r ((D.L w)^2) = mean D ∅ r ((D.L x)^2) := by
    simpa only [Pi.pow_def] using uniform D r w x (φ := fun t => t^2) (by fun_prop)
  linarith [eq u,eq v,eq y]

theorem fourth (D : Plane X) (r x : X) : mean D ∅ r ((D.L x)^2) = 1/5 := by
  obtain ⟨y,z,_,b,_⟩ := meridian D x x
  have e : (D.L x)^2 + D.L x * D.L y + D.L x * D.L z = D.L x := by
    funext w
    simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply]
    have k := D.parseval b w
    rw [D.symm w x,D.symm w y,D.symm w z] at k
    linarith [congrArg (fun t => D.L x w * t) k]
  have j := congrArg (mean D ∅ r) e
  rw [map_add,map_add,second] at j
  linarith [mixed r b.1,mixed r b.2.1]


theorem positive_orbit (hf : Continuous f) (r : X)
    (h : ∀ z, 0 ≤ mean P s z f) : 0 ≤ mean P ∅ r f := by
  let F := fun (g : Motion P ∅) (u : Motion P s) => f (act u (act g r))
  have ct : Continuous (Function.uncurry F) :=
    hf.comp (eval.comp (continuous_snd.prodMk ((eval_const r).comp continuous_fst)))
  have a (g) : 0 ≤ ∫ u, F g u ∂prob P s := by
    rw [← integral_eq (f := F g) (hf.comp (eval_const _))]
    exact h _
  have b (u) : (∫ g, F g u ∂prob P ∅) = mean P ∅ r f := by
    have c : Continuous (F · u) := ct.comp (continuous_id.prodMk continuous_const)
    rw [← integral_eq c]
    exact invariant hf u r
  have k : 0 ≤ ∫ g, (∫ u, F g u ∂prob P s) ∂prob P ∅ := integral_nonneg a
  rw [integral_integral_swap_of_hasCompactSupport ct (.of_compactSpace _)] at k
  simp_rw [b] at k
  simpa using k

def radial (P : Plane X) (f : X → ℝ) (x : X) (t : ℝ) :=
  mean P {x} (P.pol x x t 0) f

theorem radial_eq (P : Plane X) (hf : Continuous f) (x z : X) :
    radial P f x (P.L x z) = mean P {x} z f := by
  obtain ⟨g,h⟩ := shift P x (P.pol x x (P.L x z) 0) z (P.height _ _ _ _ (P.range _ _))
  exact ((orbit hf g _).symm.trans (by rw [h]))

theorem pole (P : Plane X) (hf : Continuous f) (x : X) : radial P f x 1 = f x := by
  have e := radial_eq P hf x x
  rw [(P.unit _ _).mpr rfl] at e
  rw [e]
  change J P {x} (fun g => f (act g x)) = f x
  simp only [fixed _ x (mem_singleton x),const]

def Estimate (P : Space X) (f : X → ℝ) (R : ℝ) :=
  ∀ x y z, Frame P.L x y z → |f x + f y + f z| ≤ R

theorem frame_sum {R : ℝ} (hf : Continuous f) (b : Estimate P f R)
    (s : Set X) {x y z : X} (k : Frame P.L x y z) :
    |mean P s x f + mean P s y f + mean P s z f| ≤ R := by
  let F := fun x (g : Motion P s) => f (act g x)
  have c (x) : Continuous (F x) := hf.comp (eval_const x)
  change |J P s (F x) + J P s (F y) + J P s (F z)| ≤ R
  rw [← map_add,← map_add]
  apply bounded (((c x).add (c y)).add (c z))
  intro g
  apply b
  unfold Frame
  exact ⟨(preserve g _ _).trans k.1,(preserve g _ _).trans k.2.1,(preserve g _ _).trans k.2.2⟩

theorem triple {R : ℝ} (hf : Continuous f) (bound : Bound D f R)
    (x : X) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (eq : a+b+c = 1) :
    |radial D f x a + radial D f x b + radial D f x c| ≤ R := by
  obtain ⟨u,v,w,k,i,j,l⟩ := prescribed D x ha hb (by linarith)
  have m : D.L x w = c := by linarith
  rw [← i,← j,← m,radial_eq D hf,radial_eq D hf,radial_eq D hf]
  exact frame_sum (P := geometry D) hf bound _ k

def weighted (D : Space X) (r : X) (f : X → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun k := mean D ∅ r (k*f)
  map_add' k l := by rw [add_mul,map_add]
  map_smul' c k := by rw [smul_mul_assoc,map_smul]; rfl

theorem mean_bound {R : ℝ} (hf : Continuous f) (b : Bound D f R) (r : X) :
    |3*weighted D r f (fun _ => 1)| ≤ R := by
  obtain ⟨x,y,_,k,_⟩ := meridian D r r
  have h := frame_sum (P := geometry D) hf b ∅ k
  rw [independent D hf x r,independent D hf y r] at h
  change |3*mean D ∅ r (1*f)| ≤ R
  rw [one_mul]
  exact (by convert h using 2; ring)

def test (a b c d e : ℝ) (t v : ℝ) :=
  a+b*t+c*t^2+d*RealSlice.kernel t*v+e*t*RealSlice.kernel t

theorem test_orbit (D : Plane X) (hf : Continuous f) (x z : X) (a b c d e : ℝ) :
    mean D {x} z (fun y => test a b c d e (D.L x y) (f y)) =
      test a b c d e (D.L x z) (radial D f x (D.L x z)) := by
  rw [radial_eq D hf]
  let t := D.L x z
  have h (g : Motion D {x}) : D.L x (act g z) = t := by
    simpa only [fixed g x (mem_singleton x)] using preserve g x z
  change J D {x} (fun g => test a b c d e (D.L x (act g z)) (f (act g z))) =
    test a b c d e t (J D {x} (fun g => f (act g z)))
  simp only [h]
  let F := fun g : Motion D {x} => f (act g z)
  change J D {x} ((fun _ => a+b*t+c*t^2) + (d*RealSlice.kernel t) • F +
    (fun _ => e*t*RealSlice.kernel t)) = _
  rw [map_add,map_add,map_smul,const,const,smul_eq_mul]
  rfl

theorem moments (D : Plane X) (hf : Continuous f) (r x : X) :
    RealSlice.Moments (radial D f x)
      (weighted D r f (fun z => RealSlice.kernel (D.L x z))) := by
  intro a b c d e pos
  let F := fun z => test a b c d e (D.L x z) (f z)
  have h : Continuous F := by
    have := row D x
    unfold F test RealSlice.kernel
    fun_prop
  have k := positive_orbit (P := geometry D) (s := {x}) h r (fun z => by
    unfold F
    rw [test_orbit D hf]
    exact pos _ (D.range x z))
  let w := fun z => RealSlice.kernel (D.L x z)
  have eq : F = (fun _ => a) + b • D.L x + c • ((D.L x)^2) + d • (w*f) +
      e • ((15/2:ℝ) • ((D.L x)^2) - (3/2:ℝ) • D.L x) := by
    funext z
    simp only [F,test,w,RealSlice.kernel,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
      Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    ring
  rw [eq] at k
  simp only [map_add,map_sub,map_smul,smul_eq_mul,normalize,second,fourth] at k
  change 0 ≤ a+b/3+c/5+d*mean D ∅ r (w*f)+e
  linarith only [k]

theorem integration [Nonempty X] (D : Plane X) : RealSlice.Integration D := by
  intro f R hf b
  let r := Classical.arbitrary X
  refine ⟨⟨weighted D r f,mean_bound hf b r,radial D f,pole D hf,?_,
    triple hf b,moments D hf r⟩⟩
  intro x
  obtain ⟨z,_,h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.abs.continuousOn
  refine ⟨|f z|,fun t _ => ?_⟩
  change |J D {x} (fun g => f (act g (D.pol x x t 0)))| ≤ _
  exact bounded (hf.comp (eval_const _)) (fun g => h (mem_univ _))

theorem realSlices [Nonempty X] {T : Type*} [AddCommGroup T] [Module ℝ T]
    {M : Fields.Model T} [PseudoMetricSpace {z // M.ray z}]
    (charts : RealSlice.Charts M D) {g : T → ℝ} {R B : ℝ}
    (hr : 0 ≤ R) (hb : ∀ z, M.ray z → |g z| ≤ B) (hf : Radial.FrameBound M g R) :
    Radial.RealSlices M g B R :=
  RealSlice.realSlices charts (integration D) hr hb hf


def Balanced (P : Space X) (x y : X) := ∃ u v w t, ∀ z, ∃ a b : ℝ,
    a^2+b^2 = P.L x z*P.L y z ∧
    P.L u z = (P.L x z + P.L y z)/2+a ∧ P.L v z = (P.L x z + P.L y z)/2-a ∧
    P.L w z = (P.L x z + P.L y z)/2+b ∧ P.L t z = (P.L x z + P.L y z)/2-b
/-- Incidence, transitivity and the four balanced superpositions of two
orthogonal complex rays. The two real coordinates are the components of
the product of their amplitudes. -/
structure Unitary (P : Space X) : Prop where
  range : ∀ x y, P.L x y ∈ Icc (0:ℝ) 1
  parseval : ∀ {x y z}, Frame P.L x y z → ∀ w, P.L x w + P.L y w + P.L z w = 1
  prescribed : ∀ p (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b ≤ 1 →
    ∃ x y z, Frame P.L x y z ∧ P.L p x = a ∧ P.L p y = b ∧ P.L p z = 1-(a+b)
  move : ∀ x y, ∃ g : Motion P ∅, act g x = y
  shift : ∀ p x y, P.L p x = P.L p y → ∃ g : Motion P {p}, act g x = y
  balanced : ∀ x y, P.L x y = 0 → Balanced P x y


omit [CompactSpace X] in
theorem complete_frame (U : Unitary P) (x : X) : ∃ y z, Frame P.L x y z := by
  obtain ⟨a,b,c,k,h,_⟩ := U.prescribed x 1 0 (by norm_num) le_rfl (by norm_num)
  rw [(P.unit _ _).mp h]
  exact ⟨b,c,k⟩

theorem complex_uniform (U : Unitary P) (r x y : X) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    mean P ∅ r (fun z => φ (P.L x z)) = mean P ∅ r (fun z => φ (P.L y z)) := by
  obtain ⟨g,rfl⟩ := U.move x y
  have ct : Continuous (fun z => φ (P.L (act g x) z)) := hφ.comp (row P (act g x))
  rw [← invariant ct g r]
  simp only [preserve]

theorem complex_second (U : Unitary P) (r x : X) : mean P ∅ r (P.L x) = 1/3 := by
  obtain ⟨y,z,b⟩ := complete_frame U x
  have e : P.L x + P.L y + P.L z = fun _ => 1 := funext (U.parseval b)
  have k := congrArg (mean P ∅ r) e
  rw [map_add,map_add,normalize] at k
  have eq (a) : mean P ∅ r (P.L a) = mean P ∅ r (P.L x) :=
    complex_uniform U r a x continuous_id
  linarith [eq y,eq z]

theorem complex_mixed (U : Unitary P) (r : X) (h : P.L x y = 0) :
    2*mean P ∅ r (P.L x * P.L y) = mean P ∅ r ((P.L x)^2) := by
  obtain ⟨u,v,w,t,k⟩ := U.balanced x y h
  have e : (P.L u)^2+(P.L v)^2+(P.L w)^2+(P.L t)^2 =
      (P.L x)^2+(P.L y)^2+(4:ℝ) • (P.L x * P.L y) := by
    funext z
    obtain ⟨a,b,d,i,j,l,m⟩ := k z
    simp only [Pi.smul_apply,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul,i,j,l,m]
    linarith only [d]
  have a := congrArg (mean P ∅ r) e
  simp only [map_add,map_smul,smul_eq_mul] at a
  have eq (p) : mean P ∅ r ((P.L p)^2) = mean P ∅ r ((P.L x)^2) := by
    simpa only [Pi.pow_def] using complex_uniform U r p x (φ := fun t => t^2) (by fun_prop)
  linarith [eq u,eq v,eq w,eq t,eq y]

theorem complex_fourth (U : Unitary P) (r x : X) : mean P ∅ r ((P.L x)^2) = 1/6 := by
  obtain ⟨y,z,b⟩ := complete_frame U x
  have e : (P.L x)^2 + P.L x * P.L y + P.L x * P.L z = P.L x := by
    funext w
    simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply]
    linarith [congrArg (fun t => P.L x w * t) (U.parseval b w)]
  have j := congrArg (mean P ∅ r) e
  rw [map_add,map_add,complex_second U] at j
  linarith [complex_mixed U r b.1,complex_mixed U r b.2.1]

omit [CompactSpace X] in
theorem latitude_exists (U : Unitary P) (x : X) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ z, P.L x z = t := by
  obtain ⟨z,_,_,_,k,_⟩ := U.prescribed x t 0 ht.1 le_rfl (by simpa using ht.2)
  exact ⟨z,k⟩

def rep (U : Unitary P) (x : X) (t : ℝ) : X :=
  if h : t ∈ Icc (0:ℝ) 1 then (latitude_exists U x t h).choose else x

def profile (U : Unitary P) (f : X → ℝ) (x : X) (t : ℝ) :=
  mean P {x} (rep U x t) f

theorem profile_eq (U : Unitary P) (hf : Continuous f) (x z : X) :
    profile U f x (P.L x z) = mean P {x} z f := by
  have k : P.L x (rep U x (P.L x z)) = P.L x z := by
    rw [rep,dif_pos (U.range _ _)]
    exact (latitude_exists U _ _ (U.range x z)).choose_spec
  obtain ⟨g,h⟩ := U.shift x _ _ k
  exact ((orbit hf g _).symm.trans (by rw [h]))

theorem complex_pole (U : Unitary P) (hf : Continuous f) (x : X) : profile U f x 1 = f x := by
  have e := profile_eq U hf x x
  rw [(P.unit _ _).mpr rfl] at e
  rw [e]
  change J P {x} (fun g => f (act g x)) = f x
  simp only [fixed _ x (mem_singleton x),const]

theorem complex_triple (U : Unitary P) {R : ℝ} (hf : Continuous f) (bound : Estimate P f R)
    (x : X) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (eq : a+b+c = 1) :
    |profile U f x a + profile U f x b + profile U f x c| ≤ R := by
  obtain ⟨u,v,w,k,i,j,l⟩ := U.prescribed x a b ha hb (by linarith)
  have m : P.L x w = c := by linarith
  rw [← i,← j,← m,profile_eq U hf,profile_eq U hf,profile_eq U hf]
  exact frame_sum (P := P) hf bound _ k

theorem complex_mean_bound (U : Unitary P) {R : ℝ} (hf : Continuous f) (b : Estimate P f R) (r : X) :
    |3*weighted P r f (fun _ => 1)| ≤ R := by
  obtain ⟨x,y,k⟩ := complete_frame U r
  have h := frame_sum (P := P) hf b ∅ k
  have eq (w) : mean P ∅ w f = mean P ∅ r f := by
    obtain ⟨g,e⟩ := U.move r w
    exact e ▸ orbit hf g r
  rw [eq x,eq y] at h
  change |3*mean P ∅ r (1*f)| ≤ R
  rw [one_mul]
  exact (by convert h using 2; ring)

def complex_test (a b c d e : ℝ) (t v : ℝ) :=
  a+b*t+c*t^2+d*Radial.kernel t*v+e*t*Radial.kernel t

theorem complex_test_orbit (U : Unitary P) (hf : Continuous f) (x z : X) (a b c d e : ℝ) :
    mean P {x} z (fun y => complex_test a b c d e (P.L x y) (f y)) =
      complex_test a b c d e (P.L x z) (profile U f x (P.L x z)) := by
  rw [profile_eq U hf]
  let t := P.L x z
  have h (g : Motion P {x}) : P.L x (act g z) = t := by
    simpa only [fixed g x (mem_singleton x)] using preserve g x z
  change J P {x} (fun g => complex_test a b c d e (P.L x (act g z)) (f (act g z))) =
    complex_test a b c d e t (J P {x} (fun g => f (act g z)))
  simp only [h]
  let F := fun g : Motion P {x} => f (act g z)
  change J P {x} ((fun _ => a+b*t+c*t^2) + (d*Radial.kernel t) • F +
    (fun _ => e*t*Radial.kernel t)) = _
  rw [map_add,map_add,map_smul,const,const,smul_eq_mul]
  rfl

theorem complex_moments (U : Unitary P) (hf : Continuous f) (r x : X) :
    Radial.Moments (profile U f x)
      (weighted P r f (fun z => Radial.kernel (P.L x z))) := by
  intro a b c d e pos
  let F := fun z => complex_test a b c d e (P.L x z) (f z)
  have h : Continuous F := by
    have := row P x
    unfold F complex_test Radial.kernel
    fun_prop
  have k := positive_orbit (P := P) (s := {x}) h r (fun z => by
    unfold F
    rw [complex_test_orbit U hf]
    exact pos _ (U.range x z))
  let w := fun z => Radial.kernel (P.L x z)
  have eq : F = (fun _ => a) + b • P.L x + c • ((P.L x)^2) + d • (w*f) +
      e • ((12:ℝ) • ((P.L x)^2) - (3:ℝ) • P.L x) := by
    funext z
    simp only [F,complex_test,w,Radial.kernel,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
      Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    ring
  rw [eq] at k
  simp only [map_add,map_sub,map_smul,smul_eq_mul,normalize,complex_second U,complex_fourth U] at k
  change 0 ≤ a+b/3+c/6+d*mean P ∅ r (w*f)+e
  linarith only [k]


variable {T : Type*} [AddCommGroup T] [Module ℝ T] {M : Fields.Model T}
  [MetricSpace {z // M.ray z}] [CompactSpace {z // M.ray z}]

/-- The overlap in its first argument is the restriction of a linear
functional. No topology on the ambient vector space is needed. -/
structure ModelSpace (M : Fields.Model T) [MetricSpace {z // M.ray z}] where
  rays : Space {z // M.ray z}
  geometry : Unitary rays
  frames : ∀ x y z, Frame rays.L x y z → M.frame x.val y.val z.val
  score : {z // M.ray z} → T →ₗ[ℝ] ℝ
  overlap : ∀ x y, score y x.val = rays.L x y

def kernelMap (A : ModelSpace M) : T →ₗ[ℝ] ({z // M.ray z} → ℝ) where
  toFun x z := 12*A.score z x - 3*M.tr x
  map_add' x y := by
    funext z
    simp only [map_add,Pi.add_apply]
    ring
  map_smul' c x := by
    funext z
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

omit [CompactSpace {z // M.ray z}] in
theorem kernel_eq (A : ModelSpace M) (x : {z // M.ray z}) :
    kernelMap A x.val = fun z => Radial.kernel (A.rays.L x z) := by
  funext z
  change 12*A.score z x.val - 3*M.tr x.val = _
  rw [A.overlap,M.trace_one _ x.property]
  unfold Radial.kernel
  ring

theorem averages (A : ModelSpace M) (g : T → ℝ) (B R : ℝ)
    (hg : Continuous (fun x : {z // M.ray z} => g x))
    (hb : ∀ x, M.ray x → |g x| ≤ B) (hf : Radial.FrameBound M g R) :
    Nonempty (Radial.Averages M g B R) := by
  classical
  let r : {z // M.ray z} := ⟨M.refRay 0,M.ref_mem 0⟩
  let F : {z // M.ray z} → ℝ := fun z => g z
  let W := weighted A.rays r F
  let u : T → {z // M.ray z} := fun x => if h : M.ray x then ⟨x,h⟩ else r
  have est : Estimate A.rays F R := fun x y z k => hf _ _ _ (A.frames x y z k)
  refine ⟨⟨W.comp (kernelMap A),W (fun _ => 1),complex_mean_bound A.geometry hg est r,
    fun x => profile A.geometry F (u x),?_,?_,?_,?_⟩⟩
  · intro x hx
    change profile A.geometry F (u x) 1 = g x
    rw [complex_pole (f := F) A.geometry hg]
    simp only [u,dif_pos hx,F]
  · intro x _ t _
    let v := rep A.geometry (u x) t
    change |J A.rays {u x} (fun h => F (act h v))| ≤ B
    exact bounded (hg.comp (eval_const _)) (fun h => hb _ (act h v).property)
  · intro x _
    exact complex_triple A.geometry hg est (u x)
  · intro x hx
    rw [LinearMap.comp_apply,kernel_eq A (⟨x,hx⟩ : {z // M.ray z})]
    simp only [u,dif_pos hx]
    exact complex_moments A.geometry hg r _

theorem scalarFit [Nonempty X] (A : ModelSpace M) (charts : RealSlice.Charts M D) :
    Fields.ScalarFit M Constants.G₁ := by
  intro g b e he hb hf
  exact RealSlice.unrestricted charts (integration D) he hb hf (averages A)

theorem rayInputs [Nonempty X] (A : ModelSpace M) (charts : RealSlice.Charts M D)
    {g : T → ℝ} {B R : ℝ} (hr : 0 ≤ R) (hb : ∀ x, M.ray x → |g x| ≤ B)
    (hf : Radial.FrameBound M g R) : Radial.RayInputs M g B R Constants.G₁ :=
  Or.inr ⟨rfl,inferInstance,realSlices charts hr hb hf,averages A⟩


/-- A single real form and a single pair of orthogonal axes suffice.
Transport is an equality of Gram data, not a statement about integrals. -/
structure Coordinates (M : Fields.Model T) [MetricSpace {z // M.ray z}] (D : Plane X) where
  rays : Space {z // M.ray z}
  range : ∀ x y, rays.L x y ∈ Icc (0:ℝ) 1
  chord : ∀ x y, √(1-rays.L x y) ≤ dist x y
  frames : ∀ x y z, Frame rays.L x y z → M.frame x.val y.val z.val
  score : {z // M.ray z} → T →ₗ[ℝ] ℝ
  normalized : ∀ y, score y M.unit = 1
  overlap : ∀ x y, score y x.val = rays.L x y
  realForm : X → {z // M.ray z}
  realOverlap : ∀ u v, rays.L (realForm u) (realForm v) = D.L u v
  transport : ∀ x y u v, rays.L x y = rays.L u v →
    ∃ g : Equiv.Perm {z // M.ray z}, (∀ a b, rays.L (g a) (g b) = rays.L a b) ∧
      g x = u ∧ g y = v
  axes : ∃ x y, rays.L x y = 0 ∧ Balanced rays x y

omit [CompactSpace X] [CompactSpace {z // M.ray z}] in
theorem axes (C : Coordinates M D) (x y) (h : C.rays.L x y = 0) :
    Balanced C.rays x y := by
  obtain ⟨p,q,hp,u,v,w,t,k⟩ := C.axes
  obtain ⟨g,iso,rfl,rfl⟩ := C.transport p q x y (hp.trans h.symm)
  refine ⟨g u,g v,g w,g t,?_⟩
  intro z
  obtain ⟨a,rfl⟩ := g.surjective z
  simp only [iso]
  exact k a

omit [CompactSpace X] [CompactSpace {z // M.ray z}] in
theorem unitary [Nonempty X] (C : Coordinates M D) : Unitary C.rays := by
  have move (x y) : ∃ g : Motion C.rays ∅, act g x = y := by
    obtain ⟨g,i,e,_⟩ := C.transport x x y y
      (((C.rays.unit _ _).mpr rfl).trans ((C.rays.unit _ _).mpr rfl).symm)
    exact ⟨(⟨g,i,by simp⟩ : ↥(motions C.rays ∅)),e⟩
  refine ⟨C.range,?_,?_,move,?_,axes C⟩
  · intro x y z b p
    obtain ⟨_,_,_,e⟩ := M.basis _ _ _ (C.frames x y z b)
    have k := congrArg (C.score p) e
    rw [map_add,map_add,C.normalized,C.overlap,C.overlap,C.overlap] at k
    exact k
  · intro p a b ha hb h
    let q := Classical.arbitrary X
    obtain ⟨x,y,z,k,i,j,l⟩ := prescribed D q ha hb h
    obtain ⟨g,rfl⟩ := move (C.realForm q) p
    refine ⟨act g (C.realForm x),act g (C.realForm y),act g (C.realForm z),?_⟩
    simp only [Frame,preserve,C.realOverlap]
    exact ⟨k,i,j,l⟩
  · intro p x y h
    obtain ⟨g,i,j,k⟩ := C.transport p x p y h
    refine ⟨(⟨g,i,?_⟩ : ↥(motions C.rays {p})),k⟩
    rintro _ rfl
    exact j

def modelSpace [Nonempty X] (C : Coordinates M D) : ModelSpace M :=
  ⟨C.rays,unitary C,C.frames,C.score,C.overlap⟩

omit [CompactSpace X] [CompactSpace {z // M.ray z}] in
theorem charts [Nonempty X] (C : Coordinates M D) : RealSlice.Charts M D := by
  intro x y
  let u := Classical.arbitrary X
  let v := D.pol u u (C.rays.L x y) 0
  have eq : D.L u v = C.rays.L x y := D.height _ _ _ _ (C.range _ _)
  obtain ⟨g,i,j,k⟩ := C.transport (C.realForm u) (C.realForm v) x y
    ((C.realOverlap _ _).trans eq)
  refine ⟨fun z => (g (C.realForm z)).val,u,v,congrArg Subtype.val j,
    congrArg Subtype.val k,fun z => (g (C.realForm z)).property,?_,?_⟩
  · intro a b c h
    apply C.frames
    simp only [Frame,i,C.realOverlap]
    exact h
  · rw [eq]
    exact C.chord x y

theorem unrestricted [Nonempty X] (C : Coordinates M D) :
    Fields.ScalarFit M Constants.G₁ :=
  scalarFit (modelSpace C) (charts C)

end EMG.Invariant
