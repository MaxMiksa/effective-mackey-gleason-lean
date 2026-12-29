import EffectiveMackeyGleason.FactorCut

noncomputable section
namespace EMG.CenterCut
open Operator Averaging TracialCut Compression Finset
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  {A : Type*} [CStarAlgebra A] {B : X → Type*} [∀ x, CStarAlgebra (B x)]
  {I : Type*}

/-- A finite family of clopen patches suffices. The predicate on a section
is pointwise, so overlapping patches need no compatibility. -/
theorem paste {Y : Type*} (zeroDim : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U)
    (ok : Y → Prop) (target : Y → X → Prop)
    (mix : ∀ V : Set X, IsClopen V → ∀ y z, ok y → ok z →
      ∃ t, ok t ∧ (∀ x ∈ V, target y x → target t x) ∧ (∀ x ∉ V, target z x → target t x))
    (op : ∀ y, ok y → IsOpen {x | target y x})
    (localGood : ∀ x, ∃ y, ok y ∧ target y x) :
    ∃ t, ok t ∧ ∀ x, target t x := by
  classical
  choose y good chosen using localGood
  choose V hv inside sub using fun x =>
    zeroDim x _ (op (y x) (good x)) (chosen x)
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hv x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,inside x⟩)
  have aux (r : Finset X) : ∃ t, ok t ∧ ∀ x ∈ ⋃ i ∈ r, V i, target t x := by
    induction r using Finset.induction_on with
    | empty => exact ⟨_,good (Classical.arbitrary X),by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,h⟩ := ih
      obtain ⟨t,ht,left,right⟩ := mix (V i) (hv i) _ _ (good i) hz
      refine ⟨t,ht,fun x hx => ?_⟩
      by_cases m : x ∈ V i
      · exact left x m (sub i m)
      · apply right x m
        apply h
        simpa only [Finset.set_biUnion_insert,Set.mem_union,m,false_or] using hx
  obtain ⟨t,ht,h⟩ := aux s
  exact ⟨t,ht,fun x => h x (cover (Set.mem_univ x))⟩

/-- The central rank function is fixed before the table is chosen.
Lifting is required only for individual projections of that rank. -/
structure Fibers (A : Type*) [CStarAlgebra A] (B : X → Type*) [∀ x, CStarAlgebra (B x)] where
  ev : ∀ x, A →⋆ₐ[ℂ] B x
  state : ∀ x, State (B x)
  rank : X → ℝ
  dim : ∀ x, Dimension (state x) (rank x)
  avg : ∀ x, Dixmier (state x).t
  spec : ∀ x, Spectral (B x)
  continuous : ∀ a, Continuous (fun x => (state x).t (ev x a))
  zeroDim : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U
  central : ∀ V : Set X, IsClopen V → ∃ z : A, Projection z ∧
    (∀ a, z*a = a*z) ∧ (∀ x ∈ V, ev x z = 1) ∧ (∀ x ∉ V, ev x z = 0)
  lift : ∀ x b, Projection b → (state x).t b = rank x →
    ∃ a, Projection a ∧ ev x a = b ∧ ∀ y, (state y).t (ev y a) = rank y

variable (F : Fibers A B)

omit [CompactSpace X] [Nonempty X] in
theorem image (x : X) {p : A} (hp : Projection p) : Projection (F.ev x p) :=
  ⟨hp.1.map _,by rw [← map_mul,hp.2]⟩

theorem glue_proj {z a b : A} (hz : Projection z) (h : ∀ y, z*y = y*z)
    (ha : Projection a) (hb : Projection b) : Projection (z*a+(1-z)*b) := by
  have eq (y : A) : (1-z)*y = y*(1-z) := by rw [sub_mul,mul_sub,one_mul,mul_one,h]
  have hk := complement hz
  have orth : z*(1-z) = 0 := by rw [mul_sub,mul_one,hz.2,sub_self]
  constructor
  · rw [IsSelfAdjoint,star_add,star_mul,star_mul,ha.1.star_eq,hb.1.star_eq,hz.1.star_eq,
      hk.1.star_eq,h a,eq b]
  · rw [add_mul,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
    rw [mul_assoc z a z,← h a,← mul_assoc,hz.2,mul_assoc z a a,ha.2,
      mul_assoc z a (1-z),← eq a,← mul_assoc,orth,zero_mul,zero_mul,add_zero,
      mul_assoc (1-z) b z,← h b,← mul_assoc,eq z,orth,zero_mul,zero_mul,zero_add,
      mul_assoc (1-z) b (1-z),← eq b,← mul_assoc,hk.2,mul_assoc (1-z) b b,hb.2]

def balanced (e : A) := Projection e ∧ ∀ x, (F.state x).t (F.ev x e) = F.rank x

theorem select_section (G : ∀ x, B x → ℝ) (H : X → ℝ)
    (op : ∀ e, balanced F e → IsOpen {x | H x < G x (F.ev x e)})
    (good : ∀ x, ∃ b, Projection b ∧ (F.state x).t b = F.rank x ∧ H x < G x b) :
    ∃ e, balanced F e ∧ ∀ x, H x < G x (F.ev x e) := by
  refine paste F.zeroDim (balanced F) (fun e x => H x < G x (F.ev x e)) ?_ op ?_
  · intro V hV a b ha hb
    obtain ⟨z,hz,h,one,zero⟩ := F.central V hV
    let e := z*a+(1-z)*b
    have i (x) (m : x ∈ V) : F.ev x e = F.ev x a := by simp [e,one x m]
    have j (x) (m : x ∉ V) : F.ev x e = F.ev x b := by simp [e,zero x m]
    refine ⟨e,⟨glue_proj hz h ha.1 hb.1,?_⟩,fun x m => by dsimp only; rw [i x m]; exact id,
      fun x m => by dsimp only; rw [j x m]; exact id⟩
    intro x
    by_cases m : x ∈ V
    · rw [i x m,ha.2]
    · rw [j x m,hb.2]
  · intro x
    obtain ⟨b,h,t,k⟩ := good x
    obtain ⟨a,p,r,l⟩ := F.lift x b h t
    exact ⟨a,⟨p,l⟩,by dsimp only; rw [r]; exact k⟩


def r (p : A) (x : X) := (F.state x).t (F.ev x p)
def weight (p : A) (w : ℝ) (x : X) := w/(h (r F p x)+rho)

omit [CompactSpace X] [Nonempty X] in
theorem weight_cont (p : A) (w : ℝ) : Continuous (weight F p w) := by
  have l : Continuous (r F p) := F.continuous p
  exact continuous_const.div
    ((l.mul (continuous_const.sub l)).sqrt.add continuous_const)
    (fun x => (add_pos_of_nonneg_of_pos (h_nonneg _) rho_pos).ne')

theorem common_selection [Fintype I] (s : Finset I) (p : I → A) (w : I → ℝ)
    (hp : ∀ i ∈ s, Projection (p i)) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ e, balanced F e ∧ ∀ x,
      (∑ i ∈ s, weight F (p i) (w i) x * (r F (p i) x * (1 - r F (p i) x))) - 8*rho <
      64 * gain (F.state x) s (fun i => weight F (p i) (w i) x)
        (fun i => F.ev x (p i)) (F.ev x e) := by
  let G := fun x (b : B x) => 64 * gain (F.state x) s (fun i => weight F (p i) (w i) x)
    (fun i => F.ev x (p i)) b
  let H := fun x => (∑ i ∈ s, weight F (p i) (w i) x * (r F (p i) x * (1 - r F (p i) x))) - 8*rho
  refine select_section F G H ?_ ?_
  · intro e _
    apply isOpen_lt
    · apply Continuous.sub _ continuous_const
      apply continuous_finset_sum
      intro i _
      have l : Continuous (r F (p i)) := F.continuous _
      exact (weight_cont F _ _).mul (l.mul (continuous_const.sub l))
    · apply continuous_const.mul
      apply continuous_finset_sum
      intro i _
      apply (weight_cont F _ _).mul
      simpa only [map_mul,map_sub,map_one] using F.continuous (e*p i*(1-e)*p i)
  · intro x
    have ha (i) (hi : i ∈ s) : 0 ≤ weight F (p i) (w i) x :=
      div_nonneg (hw _ hi) (add_nonneg (h_nonneg _) rho_pos.le)
    obtain ⟨b,hb,t,l⟩ := common_gain (F.dim x) (F.avg x) (F.spec x) (fun i => F.ev x (p i))
      (fun i hi => image F x (hp i hi)) ha
    exact ⟨b,hb,t,lt_of_lt_of_le (sub_lt_self _ (mul_pos (by norm_num) rho_pos)) l⟩

theorem threshold [Fintype I] (s : Finset I) (p : I → A) (w : I → ℝ)
    (hp : ∀ i ∈ s, Projection (p i)) (hw : ∀ i ∈ s, 0 ≤ w i) (W : ∑ i ∈ s, w i ≤ 8) :
    ∃ e, balanced F e ∧ ∀ x,
      ((∑ i ∈ s, w i * h (r F (p i) x)) - 16*rho) / 64 ≤
      ∑ i ∈ s, weight F (p i) (w i) x * energy (F.state x) (F.ev x e) (F.ev x (p i)) := by
  obtain ⟨e,he,l⟩ := common_selection F s p w hp hw
  refine ⟨e,he,fun x => ?_⟩
  have prob (i) (hi : i ∈ s) : 0 ≤ r F (p i) x ∧ r F (p i) x ≤ 1 := by
    have h := image F x (hp _ hi)
    have nonneg {q : B x} (hq : Projection q) : 0 ≤ (F.state x).t q := by
      have k := (F.state x).pos q
      rwa [hq.1.star_eq,hq.2] at k
    have k := nonneg (complement h)
    rw [map_sub,(F.dim x).unit] at k
    exact ⟨nonneg h,sub_nonneg.mp k⟩
  have k := l x
  unfold gain at k
  have reg := regularization (r:=fun i => r F (p i) x) hw W prob
  unfold weight at k ⊢
  linarith

end EMG.CenterCut
