import EffectiveMackeyGleason.Boolean
import EffectiveMackeyGleason.Operator
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Cone.Extension

noncomputable section
namespace EMG.Charges
open Boolean Constants Finset Filter LinearMap
open scoped Classical Topology

variable {α I : Type*} [Fintype I] {f : Set α → ℝ} {e : ℝ}

theorem denominators (q : I → ℚ) :
    ∃ (r : ℝ) (z : I → ℤ), 0 < r ∧ ∀ i, (z i : ℝ) = r * (q i : ℝ) := by
  let m := ∏ i, (q i).den
  have hm : 0 < m := prod_pos fun i _ => (q i).den_pos
  have dv (i) : (q i).den ∣ m := dvd_prod_of_mem (fun j => (q j).den) (mem_univ i)
  choose k hk using dv
  refine ⟨m, fun i => (k i : ℤ) * (q i).num, by exact_mod_cast hm, ?_⟩
  intro i
  have hd : (0 : ℝ) < (q i).den := by exact_mod_cast (q i).den_pos
  rw [hk i, Rat.cast_def, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

theorem rational (G : Family) (d : Almost f e) (P : I → Set α) (q : I → ℚ)
    (h : ∀ a, (∑ i, if a ∈ P i then (q i : ℝ) else 0) = 0) :
    |∑ i, (q i : ℝ) * f (P i)| ≤ 41 * e * ∑ i, |(q i : ℝ)| := by
  obtain ⟨r,z,hr,hz⟩ := denominators q
  have b := signed G d P z (by
    intro a
    simpa only [mul_sum, mul_ite, mul_zero,hz] using congrArg (r * ·) (h a))
  simp only [hz,mul_assoc,abs_mul,abs_of_pos hr,← mul_sum] at b
  apply le_of_mul_le_mul_left _ hr
  exact b.trans_eq (by ring)

/-- Approximate the identity by rational linear maps. All integral
incidence equations are preserved at every index. -/
theorem rational_maps :
    ∃ L : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun n => (L n x : ℝ)) atTop (𝓝 x) := by
  let B := Module.Free.chooseBasis ℚ ℝ
  choose u _ _ hu using fun i => Real.exists_seq_rat_strictMono_tendsto (B i)
  let L := fun n => B.constr ℚ (fun i => u i n)
  refine ⟨L, fun x => ?_⟩
  induction B.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    simpa only [L,Basis.constr_basis] using hu i
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add,Rat.cast_add] using hx.add hy
  | smul c y _ hy =>
    simp only [map_smul]
    simpa only [Rat.smul_def, Rat.cast_mul,Rat.cast_id] using
      (tendsto_const_nhds (x := (c : ℝ))).mul hy

theorem real_relation (G : Family) (d : Almost f e) (P : I → Set α) (c : I → ℝ)
    (h : ∀ a, (∑ i, if a ∈ P i then c i else 0) = 0) :
    |∑ i, c i * f (P i)| ≤ 41 * e * ∑ i, |c i| := by
  obtain ⟨L,hL⟩ := rational_maps
  have left : Tendsto (fun n => ∑ i, (L n (c i) : ℝ) * f (P i)) atTop
      (𝓝 (∑ i, c i * f (P i))) :=
    tendsto_finset_sum _ fun i _ => (hL _).mul tendsto_const_nhds
  have right : Tendsto (fun n => ∑ i, |(L n (c i) : ℝ)|) atTop
      (𝓝 (∑ i, |c i|)) := tendsto_finset_sum _ fun i _ => (hL _).abs
  apply le_of_tendsto_of_tendsto left.abs ((tendsto_const_nhds (x := 41*e)).mul right)
  refine Eventually.of_forall fun n => rational G d P (fun i => L n (c i)) ?_
  intro a
  have eq := congrArg (fun x => (L n x : ℝ)) (h a)
  simpa [map_sum,apply_ite] using eq

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Spectrum Y} {g : Y → ℝ} {b : ℝ}

def OrthogonalSums (A : Spectrum Y) : Prop :=
  ∀ p q, A.proj p → A.proj q → A.proj (p + q) → A.orth p q

def join (s : Finset Y) (U : Set Y) := ∑ a ∈ s.filter (· ∈ U), a

theorem join_almost (d : Data A g b e) (o : OrthogonalSums A) (s : Finset Y)
    (hp : ∀ a ∈ s, A.proj a)
    (ho : ∀ a ∈ s, ∀ t : Finset Y, t ⊆ s → a ∉ t → A.orth a (∑ x ∈ t, x)) :
    Almost (fun U => g (join s U)) e := by
  have proj (t : Finset Y) (ht : t ⊆ s) : A.proj (∑ a ∈ t, a) := by
    induction t using Finset.induction_on with
    | empty => simpa using A.zero
    | @insert a t ha ih =>
      obtain ⟨ha',ht'⟩ := insert_subset_iff.mp ht
      rw [sum_insert ha]
      exact A.sum_proj (hp _ ha') (ih ht') (ho _ ha' _ ht' ha)
  have hj (U) : A.proj (join s U) := proj _ (filter_subset _ _)
  refine ⟨d.error_nonneg, by simp [join,d.zero], ?_⟩
  intro U V hd
  have eq : join s (U ∪ V) = join s U + join s V := by
    unfold join
    rw [← sum_union (by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact Set.disjoint_left.mp hd (mem_filter.mp ha).2 (mem_filter.mp hb).2)]
    congr 1
    ext a
    simp [and_or_left]
  have h := hj (U ∪ V)
  rw [eq] at h ⊢
  exact d.add _ _ (hj U) (hj V) (o _ _ (hj U) (hj V) h)

def atomSet (t : Finset Y) : Set Y := ↑t

theorem relation (G : Family) (d : Data A g b e) (o : OrthogonalSums A)
    (hr : Fields.Refinable A) (u : Finset {p // A.proj p}) (c : {p // A.proj p} → ℝ)
    (h : ∑ p ∈ u, c p • p.val = 0) :
    |∑ p ∈ u, c p * g p.val| ≤ 41 * e * ∑ p ∈ u, |c p| := by
  obtain ⟨s,ev,ha,ho,hp⟩ := hr u
  choose t ht he hv using fun p : ↥u => hp p.val p.property
  let P (p : ↥u) : Set Y := atomSet (t p)
  have eq (p : ↥u) : join s (P p) = p.val.val := by
    have ht' : s.filter (· ∈ P p) = t p := by
      ext x
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨ht p h,h⟩⟩
    unfold join
    rw [ht',he]
  have h' : ∑ p : ↥u, c p.val • p.val.val = 0 := by
    rw [← h]
    exact sum_attach u (fun p => c p • p.val)
  have rel (a : Y) : (∑ p : ↥u, if a ∈ P p then c p.val else 0) = 0 := by
    by_cases hs : a ∈ s
    · have z := congrArg (ev a) h'
      rw [map_sum,map_zero] at z
      refine Eq.trans (sum_congr rfl ?_) z
      intro p _
      rw [map_smul,smul_eq_mul]
      by_cases hu : a ∈ t p
      · rw [if_pos (show a ∈ P p from hu), (hv p a hs).1 hu, mul_one]
      · rw [if_neg (show a ∉ P p from hu), (hv p a hs).2 hu, mul_zero]
    · exact sum_eq_zero fun p _ => if_neg (fun h => hs (ht p h))
  have r := real_relation G (join_almost d o s (fun a h => (ha a h).1) ho) P
    (fun p => c p.val) rel
  simp only [eq] at r
  rw [← sum_attach u (fun p => c p * g p.val), ← sum_attach u (fun p => |c p|)]
  exact r

def size (x : α →₀ ℝ) : ℝ := x.sum fun _ r => |r|

theorem size_on (x : α →₀ ℝ) {s : Finset α} (h : x.support ⊆ s) :
    size x = ∑ i ∈ s, |x i| :=
  x.sum_of_support_subset h _ (by simp)

theorem size_smul (x : α →₀ ℝ) (r : ℝ) (hr : 0 < r) : size (r • x) = r * size x := by
  rw [size_on _ Finsupp.support_smul, size_on x (Subset.refl _), mul_sum]
  simp only [Finsupp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr]

theorem size_add (x y : α →₀ ℝ) : size (x+y) ≤ size x + size y := by
  rw [size_on _ Finsupp.support_add, size_on x subset_union_left,
    size_on y subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

theorem correction (G : Family) (d : Data A g b e) (o : OrthogonalSums A)
    (hr : Fields.Refinable A) :
    ∃ L : ({p // A.proj p} →₀ ℝ) →ₗ[ℝ] ℝ,
      (∀ x, Finsupp.linearCombination ℝ (fun p : {p // A.proj p} => p.val) x = 0 →
        L x = Finsupp.linearCombination ℝ (fun p => g p.val) x) ∧
      ∀ x, |L x| ≤ 41 * e * size x := by
  let P := {p // A.proj p}
  let T := Finsupp.linearCombination ℝ (fun p : P => p.val)
  let F := Finsupp.linearCombination ℝ (fun p : P => g p.val)
  let N := fun x : P →₀ ℝ => 41 * e * size x
  have pos : 0 ≤ 41 * e := mul_nonneg (by norm_num) d.error_nonneg
  have hom (r : ℝ) (hr' : 0 < r) (x) : N (r • x) = r * N x := by
    unfold N
    rw [size_smul x r hr', mul_left_comm]
  have sub (x y) : N (x + y) ≤ N x + N y := by
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (size_add x y) pos
  have dom (x : (F.toPMap (ker T)).domain) : (F.toPMap (ker T)) x ≤ N x := by
    have hx : T x.val = 0 := x.property
    change F x.val ≤ _
    unfold F
    rw [Finsupp.linearCombination_apply]
    refine (le_abs_self _).trans ?_
    simp only [Finsupp.sum,smul_eq_mul]
    exact relation G d o hr x.val.support x.val hx
  obtain ⟨L,hL,hb⟩ := exists_extension_of_le_sublinear (F.toPMap (ker T)) N hom sub dom
  refine ⟨L,fun x hx => hL ⟨x,hx⟩,fun x => abs_le.mpr ⟨?_,hb x⟩⟩
  have hn := hb (-x)
  have eq : size (-x) = size x := by simp [size,Finsupp.sum]
  unfold N at hn
  rw [map_neg,eq] at hn
  exact neg_le.mp hn

def SharpCharge (A : Spectrum Y) : Prop :=
  ∀ (g : Y → ℝ) (b e : ℝ), Data A g b e → ∃ ν : Y → ℝ, ν 0 = 0 ∧
    (∀ p q, A.proj p → A.proj q → A.orth p q → ν (p+q) = ν p + ν q) ∧
    ∀ p, A.proj p → |g p - ν p| ≤ 41*e

theorem sharp_charge (G : Family) (hr : Fields.Refinable A)
    (o : OrthogonalSums A) : SharpCharge A := by
  intro g b e d
  obtain ⟨L,hL,hb⟩ := correction G d o hr
  let P := {p // A.proj p}
  let T := Finsupp.linearCombination ℝ (fun p : P => p.val)
  let F := Finsupp.linearCombination ℝ (fun p : P => g p.val)
  let H := F - L
  let v (p : P) : P →₀ ℝ := Finsupp.single p 1
  have tv (p) : T (v p) = p.val := by simp [T,v,Finsupp.linearCombination_single]
  have fv (p) : F (v p) = g p.val := by simp [F,v,Finsupp.linearCombination_single]
  have agrees (x y) (h : T x = T y) : H x = H y := by
    have eq : L (x-y) = F (x-y) := hL _ (by change T (x-y) = 0; rw [map_sub,h,sub_self])
    rw [← sub_eq_zero, ← map_sub]
    exact sub_eq_zero.mpr eq.symm
  let ν := fun p => if hp : A.proj p then H (v ⟨p,hp⟩) else 0
  have at_proj (p) (hp : A.proj p) : ν p = H (v ⟨p,hp⟩) := dif_pos hp
  refine ⟨ν,?_,?_,?_⟩
  · rw [at_proj _ A.zero]
    exact (agrees _ 0 (by rw [tv,map_zero])).trans (map_zero H)
  · intro p q hp hq ho
    rw [at_proj _ (A.sum_proj hp hq ho), at_proj _ hp, at_proj _ hq, ← map_add]
    apply agrees
    rw [map_add,tv,tv,tv]
  · intro p hp
    let a : P := ⟨p,hp⟩
    rw [at_proj _ hp]
    change |g p - (F (v a) - L (v a))| ≤ _
    rw [fv, show a.val = p from rfl, sub_sub_cancel]
    have eq : size (v a) = 1 := by simp [size,v]
    simpa only [eq,mul_one] using hb (v a)

theorem boolean_charge (G : Family) (hr : Fields.Refinable A)
    (o : OrthogonalSums A) : Fields.BooleanCharge A := by
  intro g b e d
  obtain ⟨ν,z,k,h⟩ := sharp_charge G hr o g b e d
  exact ⟨ν,z,k,fun p hp => (h p hp).trans
    (mul_le_mul_of_nonneg_right (by norm_num [K]) d.error_nonneg)⟩

theorem charge_of_graphs (G : RegularGraph.MSS) (hr : Fields.Refinable A)
    (o : OrthogonalSums A) : Fields.BooleanCharge A :=
  boolean_charge (RegularGraph.routing_family G) hr o

theorem fit_of_graphs (G : RegularGraph.MSS) (hr : Fields.Refinable A)
    (o : OrthogonalSums A) : Fields.BooleanFit A :=
  Fields.boolean_fit hr (charge_of_graphs G hr o)

variable {M : Type*} [CStarAlgebra M]

theorem projection_product {p q : M} (hp : p*p = p) (hq : q*q = q)
    (hs : (p+q)*(p+q) = p+q) : p*q = 0 := by
  have h : p*q + q*p = 0 := by
    rw [add_mul,mul_add,mul_add,hp,hq,← add_assoc,add_assoc p,add_left_inj] at hs
    exact add_eq_left.mp hs
  have l := congrArg (p * ·) h
  have r := congrArg (· * p) h
  simp only [mul_add,← mul_assoc,hp,mul_zero] at l
  simp only [add_mul,mul_assoc,hp,zero_mul] at r
  rw [← mul_assoc,add_comm] at r
  have eq := add_right_cancel (l.trans r.symm)
  rw [← eq] at h
  have hz : (2 : ℝ) • (p*q) = 0 := by rw [two_smul,h]
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem model_sums (w : Operator.Model M) : OrthogonalSums w.spectral := by
  intro p q hp hq hs
  exact (w.orth _ _).mpr (projection_product ((w.proj _).mp hp).2
    ((w.proj _).mp hq).2 ((w.proj _).mp hs).2)

theorem model_charge (G : RegularGraph.MSS) (w : Operator.Model M)
    (hr : Fields.Refinable w.spectral) : Fields.BooleanCharge w.spectral :=
  charge_of_graphs G hr (model_sums w)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {D : Spectrum C(X, ℝ)}

structure ClopenModel (D : Spectrum C(X, ℝ)) : Prop where
  proj : ∀ p, D.proj p ↔ ∀ x, p x = 0 ∨ p x = 1
  orth : ∀ p q, D.orth p q ↔ ∀ x, p x * q x = 0

theorem clopen_sums (d : ClopenModel D) : OrthogonalSums D := by
  intro p q hp hq hs
  apply (d.orth _ _).mpr
  intro x
  have h := (d.proj _).mp hs x
  rw [ContinuousMap.add_apply] at h
  rcases (d.proj _).mp hp x with h₁|h₁ <;>
    rcases (d.proj _).mp hq x with h₂|h₂ <;> norm_num [h₁,h₂] at h ⊢

theorem clopen_refinement (d : ClopenModel D) : Fields.Refinable D := by
  intro u
  let label (x : X) (i : ↥u) : Bool := decide (i.val.val x = 1)
  let cell (r : ↥u → Bool) : C(X, ℝ) :=
    ∏ i : ↥u, if r i then i.val.val else 1 - i.val.val
  let atom (x : X) := cell (label x)
  have value (x y : X) : atom x y = if label x = label y then 1 else 0 := by
    unfold atom cell
    rw [ContinuousMap.prod_apply]
    split
    next h =>
      rw [h]
      apply prod_eq_one
      intro i _
      rcases (d.proj _).mp i.val.property y with h'|h' <;> simp [label,h']
    next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ i)
      rcases (d.proj _).mp i.val.property x with hx|hx <;>
        rcases (d.proj _).mp i.val.property y with hy|hy <;>
          simp [label,hx,hy] at hi ⊢
  have fin : (Set.range atom).Finite :=
    (Set.finite_range cell).subset (by rintro _ ⟨x,rfl⟩; exact ⟨label x,rfl⟩)
  let s := fin.toFinset
  have mem (x : X) : atom x ∈ s := fin.mem_toFinset.mpr ⟨x,rfl⟩
  have rep (a : C(X, ℝ)) (ha : a ∈ s) : ∃ x, atom x = a := fin.mem_toFinset.mp ha
  choose pt hpt using rep
  let ev (a : C(X, ℝ)) : C(X, ℝ) →L[ℝ] ℝ :=
    if ha : a ∈ s then ContinuousMap.evalCLM ℝ (pt a ha) else 0
  have hit (a : C(X, ℝ)) (ha : a ∈ s) (x : X) (hne : a x ≠ 0) : atom x = a := by
    obtain ⟨y,rfl⟩ := fin.mem_toFinset.mp ha
    rw [value] at hne
    split at hne
    next h => exact congrArg cell h.symm
    next => contradiction
  refine ⟨s,ev,?_,?_,?_⟩
  · intro a ha
    constructor
    · apply (d.proj _).mpr
      intro x
      rw [← hpt a ha,value]
      split <;> simp
    · rw [show ev a = _ from dif_pos ha]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro f
      rw [one_mul]
      exact f.norm_coe_le_norm _
  · intro a ha t ht hn
    apply (d.orth _ _).mpr
    intro x
    by_cases h : a x = 0
    · rw [h,zero_mul]
    rw [ContinuousMap.sum_apply, sum_eq_zero, mul_zero]
    intro b hb
    refine Classical.byContradiction fun hn' => hn ?_
    rw [← hit a ha x h, hit b (ht hb) x hn']
    exact hb
  · intro p hp
    let t := s.filter fun a => ev a p.val = 1
    have eval (x : X) : ev (atom x) p.val = p.val x := by
      let y := pt (atom x) (mem x)
      have eq : label y = label x := by
        have h : atom y x = 1 := by rw [show atom y = atom x from hpt _ (mem x),value,if_pos rfl]
        simpa [value] using h
      have hi := congrFun eq (⟨p,hp⟩ : ↥u)
      unfold ev
      rw [dif_pos (mem x)]
      change p.val y = p.val x
      rcases (d.proj _).mp p.property y with hy|hy <;>
        rcases (d.proj _).mp p.property x with hx|hx <;>
          simp [label,hx,hy] at hi ⊢
    refine ⟨t,filter_subset _ _,?_,?_⟩
    · ext x
      rw [ContinuousMap.sum_apply]
      have z (a : C(X, ℝ)) (ha : a ∈ t) (hne : a x ≠ 0) : p.val x = 1 := by
        rw [← eval x,hit a (mem_filter.mp ha).1 x hne]
        exact (mem_filter.mp ha).2
      rcases (d.proj _).mp p.property x with hx|hx
      · rw [hx]
        exact sum_eq_zero fun a ha => Classical.byContradiction fun h => zero_ne_one (hx.symm.trans (z a ha h))
      · rw [sum_eq_single_of_mem (atom x) (mem_filter.mpr ⟨mem x,(eval x).trans hx⟩),
          value,if_pos rfl,hx]
        intro a ha hne
        exact Classical.byContradiction fun h => hne (hit a (mem_filter.mp ha).1 x h).symm
    · intro a ha
      refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
      rw [← hpt a ha,eval]
      exact ((d.proj _).mp p.property _).resolve_right fun he =>
        h (mem_filter.mpr ⟨ha,by rw [← hpt a ha,eval,he]⟩)

theorem clopen_charge (G : RegularGraph.MSS) (d : ClopenModel D) :
    Fields.BooleanCharge D :=
  charge_of_graphs G (clopen_refinement d) (clopen_sums d)

theorem clopen_fit (G : RegularGraph.MSS) (d : ClopenModel D) : Fields.BooleanFit D :=
  Fields.boolean_fit (clopen_refinement d) (clopen_charge G d)

end EMG.Charges
