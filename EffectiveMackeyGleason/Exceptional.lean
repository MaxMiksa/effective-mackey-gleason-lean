import EffectiveMackeyGleason.Jordan

/-! Structural calculations for the special and octonionic pieces. -/

namespace EMG.Jordan

section Special

variable {R : Type*} [Ring R]

/-- Left and right compression need no positivity hypothesis. -/
theorem orthogonal_equation {p x : R} (hp : p * p = p)
    (two : ∀ z : R, z + z = 0 → z = 0) :
    (p * x + x * p = 0) = (p * x = 0 ∧ x * p = 0) := by
  apply propext
  constructor
  · intro h
    have l := congrArg (fun z => p * z) h
    have r := congrArg (fun z => z * p) h
    simp only [mul_add, add_mul, ← mul_assoc, hp, mul_zero] at l
    simp only [add_mul, mul_assoc, hp, zero_mul] at r
    rw [mul_assoc] at l
    have hpx : p * x = x * p := add_right_cancel (l.trans ((add_comm _ _).trans r).symm)
    rw [hpx] at h
    exact ⟨hpx.trans (two _ h), two _ h⟩
  · rintro ⟨h, k⟩
    rw [h, k, add_zero]

/-- The idempotence equation for Jordan multiplication after clearing halves. -/
theorem central_iff {p x : R} (hp : p * p = p) :
    p * (p * x + x * p) + (p * x + x * p) * p =
      (p * x + x * p) + (p * x + x * p) ↔ Commute p x := by
  have h₁ : p * (p * x) = p * x := by rw [← mul_assoc, hp]
  have h₂ : x * p * p = x * p := by rw [mul_assoc, hp]
  rw [mul_add, add_mul, h₁, h₂, ← mul_assoc p x p]
  constructor
  · intro h
    have k : p * x * p + p * x * p = p * x + x * p := by
      linear_combination (norm := abel) h
    have l := congrArg (fun z => p * z) k
    have r := congrArg (fun z => z * p) k
    simp only [mul_add, ← mul_assoc, hp] at l
    simp only [add_mul, mul_assoc, hp] at r
    rw [← mul_assoc p x p] at r
    exact (add_right_cancel l).symm.trans (add_left_cancel r)
  · intro h
    rw [h.eq, h₂]

variable [StarRing R] [Module ℝ R] [StarModule ℝ R]

omit [StarModule ℝ R] in
theorem reverse_word (J : Submodule ℝ R) (sa : ∀ x ∈ J, star x = x)
    (w : List R) (hw : ∀ x ∈ w, x ∈ J) : star w.prod = w.reverse.prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.prod_cons, star_mul, sa x (hw x (by simp)), ih, List.reverse_cons,
      List.prod_append, List.prod_singleton]
    exact fun y hy => hw y (by simp [hy])

def words (J : Submodule ℝ R) : Set R :=
  {x | ∃ w : List R, (∀ y ∈ w, y ∈ J) ∧ x = w.prod}

theorem reversible_span (J : Submodule ℝ R) (sa : ∀ x ∈ J, star x = x)
    (rev : ∀ w : List R, (∀ x ∈ w, x ∈ J) → w.prod + w.reverse.prod ∈ J)
    {x : R} (hx : x ∈ Submodule.span ℝ (words J)) : x + star x ∈ J := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [reverse_word J sa w hw]
    exact rev w hw
  | zero => simp
  | add x y _ _ hx hy =>
    rw [star_add, add_add_add_comm]
    exact J.add_mem hx hy
  | smul a x _ hx =>
    rw [star_smul, star_trivial, ← smul_add]
    exact J.smul_mem a hx

variable [TopologicalSpace R]

theorem reversible_closure (J : Submodule ℝ R) (sa : ∀ x ∈ J, star x = x)
    (rev : ∀ w : List R, (∀ x ∈ w, x ∈ J) → w.prod + w.reverse.prod ∈ J)
    (closed : IsClosed (J : Set R)) (symm : Continuous fun x : R => x + star x) :
    {x ∈ closure (↑(Submodule.span ℝ (words J)) : Set R) | star x = x} = (J : Set R) := by
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    have h : x + star x ∈ J :=
      (closed.preimage symm).closure_subset_iff.mpr
        (fun _ h => reversible_span J sa rev h) hx
    rw [hs, ← two_smul ℝ] at h
    simpa using J.smul_mem (2 : ℝ)⁻¹ h
  · intro hx
    exact ⟨subset_closure (Submodule.subset_span
      (show x ∈ words J from ⟨[x], by simpa, by simp⟩)), sa x hx⟩

end Special

section Selection

universe u v

/-- Projectivity of a Stonean compactum, in the section formulation. -/
def ProjectiveBase (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ (Z : Type (max u v)) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (f : Z → Y), Continuous f → Function.Surjective f →
    ∃ g : Y → Z, Continuous g ∧ Function.RightInverse g f

theorem selectCompact {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (proj : ProjectiveBase.{u,v} Y) {W : Type v} [TopologicalSpace W] [T2Space W]
    {K : Set W} (hk : IsCompact K) (R : Y → W → Prop)
    (hc : IsClosed {p : Y × W | R p.1 p.2}) (h : ∀ y, ∃ w ∈ K, R y w) :
    ∃ g : Y → W, Continuous g ∧ ∀ y, g y ∈ K ∧ R y (g y) := by
  let G := (Set.univ ×ˢ K) ∩ {p : Y × W | R p.1 p.2}
  have hg : IsCompact G := (isCompact_univ.prod hk).inter_right hc
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hg
  let f : G → Y := fun p => p.val.1
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨w, hw, hr⟩ := h y
    exact ⟨⟨(y,w), ⟨⟨Set.mem_univ _, hw⟩, hr⟩⟩, rfl⟩
  obtain ⟨s, hs, he⟩ := proj G f continuous_subtype_val.fst onto
  refine ⟨fun y => (s y).val.2, hs.subtype_val.snd, fun y => ⟨(s y).property.1.2, ?_⟩⟩
  have e : R (f (s y)) (s y).val.2 := (s y).property.2
  rw [he y] at e
  exact e

end Selection

section Entries

variable {O : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O]

theorem direction (e : O) (he : ‖e‖ = 1) (x : O) :
    ∃ u : O, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
  by_cases hx : x = 0
  · exact ⟨e, he, by simp [hx]⟩
  have h := norm_ne_zero_iff.mpr hx
  exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ h], (smul_inv_smul₀ h x).symm⟩

theorem rowHalf {a x y : ℝ} (h : a ^ 2 + x ^ 2 + y ^ 2 = a) : x ≤ 1/2 := by
  nlinarith [sq_nonneg (a - 1/2), sq_nonneg y]

variable [MulOneClass O] [StarMul O]

/-- The order of the three entries is 23, 31, 12. -/
structure ProjectionRows (a b c : ℝ) (x y z : O) : Prop where
  rowA : a ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 = a
  rowB : b ^ 2 + ‖z‖ ^ 2 + ‖x‖ ^ 2 = b
  rowC : c ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2 = c
  edgeX : (1-b-c) • x = star z * star y
  edgeY : (1-c-a) • y = star x * star z
  edgeZ : (1-a-b) • z = star y * star x

namespace ProjectionRows

variable {a b c : ℝ} {x y z : O} (H : ProjectionRows a b c x y z)
include H

theorem half : ‖x‖ ≤ 1/2 ∧ ‖y‖ ≤ 1/2 ∧ ‖z‖ ≤ 1/2 :=
  ⟨rowHalf H.rowC, rowHalf H.rowA, rowHalf H.rowB⟩

/-- No rank or associative trace theorem is needed to find a usable edge. -/
theorem pivot (nm : ∀ u v : O, ‖u * v‖ = ‖u‖ * ‖v‖) (ns : ∀ u : O, ‖star u‖ = ‖u‖) :
    1-b-c ≠ 0 ∨ 1-c-a ≠ 0 ∨ 1-a-b ≠ 0 := by
  by_contra! h
  obtain ⟨hb, hc, ha⟩ := h
  have h₁ : a = 1/2 := by linarith
  have h₂ : b = 1/2 := by linarith
  have h₃ : c = 1/2 := by linarith
  have rows := And.intro H.rowA (And.intro H.rowB H.rowC)
  rw [h₁, h₂, h₃] at rows
  have k := congrArg norm H.edgeX
  rw [hb, zero_smul, norm_zero, nm, ns, ns] at k
  rcases mul_eq_zero.mp k.symm with hy | hz
  · rw [hy] at rows
    linarith
  · rw [hz] at rows
    linarith

end ProjectionRows

variable [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

/-- One edge is solved from the other two. All products are binary. -/
theorem solveEdge (unit : ‖(1 : O)‖ = 1) {d : ℝ} (hd : d ≠ 0)
    {x y z : O} (h : d • x = star z * star y) :
    ∃ v w : O, ∃ r s t : ℝ, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      x = r • (v * star w) ∧ y = s • w ∧ z = t • star v := by
  obtain ⟨v, hv, ev⟩ := direction 1 unit (star z)
  obtain ⟨w, hw, ew⟩ := direction 1 unit y
  refine ⟨v, w, d⁻¹ * (‖star z‖ * ‖y‖), ‖y‖, ‖star z‖, hv, hw, ?_, ew, ?_⟩
  · have es : star y = ‖y‖ • star w := by
      simpa only [star_smul, star_trivial] using congrArg star ew
    calc
      x = d⁻¹ • (d • x) := (inv_smul_smul₀ hd x).symm
      _ = d⁻¹ • ((‖star z‖ • v) * (‖y‖ • star w)) :=
        congrArg (fun q => d⁻¹ • q) (h.trans (congrArg₂ (· * ·) ev es))
      _ = _ := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_assoc]
  · simpa only [star_star, star_smul, star_trivial] using congrArg star ev

theorem ProjectionRows.phases {a b c : ℝ} {x y z : O} (H : ProjectionRows a b c x y z)
    (unit : ‖(1 : O)‖ = 1) (nm : ∀ u v : O, ‖u * v‖ = ‖u‖ * ‖v‖)
    (ns : ∀ u : O, ‖star u‖ = ‖u‖) :
    ∃ u v w : O, ∃ r s t : ℝ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      (u = 1 ∨ v = 1 ∨ w = 1) ∧
      x = r • (v * star w) ∧ y = s • (w * star u) ∧ z = t • (u * star v) := by
  rcases H.pivot nm ns with hx | hy | hz
  · obtain ⟨v,w,r,s,t,hv,hw,e,f,g⟩ := solveEdge unit hx H.edgeX
    exact ⟨1,v,w,r,s,t,unit,hv,hw,Or.inl rfl,e,by simpa,by simpa⟩
  · obtain ⟨w,u,s,t,r,hw,hu,f,g,e⟩ := solveEdge unit hy H.edgeY
    exact ⟨u,1,w,r,s,t,hu,unit,hw,Or.inr (Or.inl rfl),by simpa,f,by simpa⟩
  · obtain ⟨u,v,t,r,s,hu,hv,g,e,f⟩ := solveEdge unit hz H.edgeZ
    exact ⟨u,v,1,r,s,t,hu,hv,unit,Or.inr (Or.inr rfl),by simpa,by simpa,g⟩

end Entries

section Fields

universe u v
variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {O : Type v} [NormedAddCommGroup O] [NormedSpace ℝ O] [ProperSpace O]
  [MulOneClass O] [StarMul O] [StarModule ℝ O] [IsScalarTower ℝ O O]
  [SMulCommClass ℝ O O] [ContinuousMul O] [ContinuousStar O]

/-- Three unit phases and three signed real entries. -/
abbrev FrameData (O : Type*) := (O × O × O) × (ℝ × ℝ × ℝ)

def frameSet (O : Type*) [NormedAddCommGroup O] : Set (FrameData O) :=
  let S := Metric.sphere (0 : O) 1
  let I := Set.Icc (-(1/2) : ℝ) (1/2)
  (S ×ˢ S ×ˢ S) ×ˢ (I ×ˢ I ×ˢ I)

def InFrame (x y z : O) (f : FrameData O) : Prop :=
  (f.1.1 = 1 ∨ f.1.2.1 = 1 ∨ f.1.2.2 = 1) ∧
  x = f.2.1 • (f.1.2.1 * star f.1.2.2) ∧
  y = f.2.2.1 • (f.1.2.2 * star f.1.1) ∧
  z = f.2.2.2 • (f.1.1 * star f.1.2.1)

theorem continuousFrame (proj : ProjectiveBase.{u,v} Y)
    (unit : ‖(1 : O)‖ = 1) (nm : ∀ u v : O, ‖u * v‖ = ‖u‖ * ‖v‖)
    (ns : ∀ u : O, ‖star u‖ = ‖u‖)
    {x y z : Y → O} (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (rows : ∀ p, ∃ a b c, ProjectionRows a b c (x p) (y p) (z p)) :
    ∃ g : Y → FrameData O, Continuous g ∧
      ∀ p, g p ∈ frameSet O ∧ InFrame (x p) (y p) (z p) (g p) := by
  have hs := isCompact_sphere (0 : O) 1
  have hi : IsCompact (Set.Icc (-(1/2) : ℝ) (1/2)) := isCompact_Icc
  refine selectCompact proj (K := frameSet O)
    ((hs.prod (hs.prod hs)).prod (hi.prod (hi.prod hi)))
    (fun p => InFrame (x p) (y p) (z p)) ?_ ?_
  · have h₁ : Continuous fun p : Y × FrameData O => p.2.1.1 := continuous_snd.fst.fst
    have h₂ : Continuous fun p : Y × FrameData O => p.2.1.2.1 := continuous_snd.fst.snd.fst
    have h₃ : Continuous fun p : Y × FrameData O => p.2.1.2.2 := continuous_snd.fst.snd.snd
    exact ((isClosed_eq h₁ continuous_const).union
      ((isClosed_eq h₂ continuous_const).union (isClosed_eq h₃ continuous_const))).inter
      ((isClosed_eq (hx.comp continuous_fst)
        (continuous_snd.snd.fst.smul (h₂.mul h₃.star))).inter
      ((isClosed_eq (hy.comp continuous_fst)
        (continuous_snd.snd.snd.fst.smul (h₃.mul h₁.star))).inter
       (isClosed_eq (hz.comp continuous_fst)
        (continuous_snd.snd.snd.snd.smul (h₁.mul h₂.star)))))
  · intro p
    obtain ⟨a,b,c,H⟩ := rows p
    obtain ⟨u,v,w,r,s,t,hu,hv,hw,h₁,e,f,g⟩ := H.phases unit nm ns
    have bound {q i j : O} {l : ℝ} (hq : ‖q‖ ≤ 1/2) (hi : ‖i‖ = 1) (hj : ‖j‖ = 1)
        (eq : q = l • (i * star j)) : l ∈ Set.Icc (-(1/2) : ℝ) (1/2) := by
      rw [eq, norm_smul, Real.norm_eq_abs, nm, ns, hi, hj, one_mul, mul_one] at hq
      exact abs_le.mp hq
    refine ⟨((u,v,w),(r,s,t)), ⟨?_, bound H.half.1 hv hw e,
      bound H.half.2.1 hw hu f, bound H.half.2.2 hu hv g⟩, h₁,e,f,g⟩
    exact ⟨by simpa [Metric.mem_sphere] using hu, by simpa [Metric.mem_sphere] using hv,
      by simpa [Metric.mem_sphere] using hw⟩

end Fields

section Stonean

universe u v

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]

/-- A minimal closed set mapping onto the base. -/
theorem minimalCover {Z : Type v} [TopologicalSpace Z] [CompactSpace Z]
    (f : Z → Y) (hf : Continuous f) (onto : Function.Surjective f) :
    ∃ K, Minimal (fun S : Set Z => IsClosed S ∧ ∀ y, ∃ z ∈ S, f z = y) K := by
  let family := {S : Set Z | IsClosed S ∧ ∀ y, ∃ z ∈ S, f z = y}
  have hu : Set.univ ∈ family := by
    refine ⟨isClosed_univ, fun y => ?_⟩
    obtain ⟨x,h⟩ := onto y
    exact ⟨x, Set.mem_univ _, h⟩
  suffices ∃ K ⊆ (Set.univ : Set Z), Minimal (fun S => S ∈ family) K by
    obtain ⟨K,_,h⟩ := this
    exact ⟨K,h⟩
  refine zorn_superset_nonempty family ?_ Set.univ hu
  intro C hC chain hne
  letI : Nonempty C := hne.to_subtype
  refine ⟨⋂ i : C, i.val, ⟨isClosed_iInter fun i => (hC i.property).1, ?_⟩,
    fun S hS => Set.iInter_subset (fun i : C => i.val) ⟨S,hS⟩⟩
  intro y
  let T : C → Set Z := fun i => i.val ∩ {x | f x = y}
  have closed (i : C) : IsClosed (T i) :=
    (hC i.property).1.inter (isClosed_eq hf continuous_const)
  have dir : Directed (· ⊇ ·) T := by
    intro i j
    by_cases h : i.val = j.val
    · have e : i = j := Subtype.ext h
      subst j
      exact ⟨i, Set.Subset.rfl, Set.Subset.rfl⟩
    rcases chain i.property j.property h with h | h
    · exact ⟨i, Set.Subset.rfl, fun _ hz => ⟨h hz.1,hz.2⟩⟩
    · exact ⟨j, fun _ hz => ⟨h hz.1,hz.2⟩, Set.Subset.rfl⟩
  have ne (i : C) : (T i).Nonempty := by
    obtain ⟨z,hz,e⟩ := (hC i.property).2 y
    exact ⟨z,hz,e⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T dir ne (fun i => (closed i).isCompact) closed
  have hz' := Set.mem_iInter.mp hz
  exact ⟨z, Set.mem_iInter.mpr fun i => (hz' i).1, (hz' (Classical.choice hne.to_subtype)).2⟩

/-- On a minimal cover the images of disjoint open regions have disjoint
interiors in the strong sense of containing an entire fibre. -/
theorem stoneanProjective (extreme : ∀ U : Set Y, IsOpen U → IsOpen (closure U)) :
    ProjectiveBase.{u,v} Y := by
  intro Z _ _ _ f hf onto
  obtain ⟨K,hK⟩ := minimalCover f hf onto
  have closed := hK.1.1
  have surj := hK.1.2
  let core := fun U : Set Z => (f '' (K ∩ Uᶜ))ᶜ
  have opened (U : Set Z) (h : IsOpen U) : IsOpen (core U) :=
    (hf.isClosedMap _ (closed.inter h.isClosed_compl)).isOpen_compl
  have near {x : Z} (hx : x ∈ K) {U : Set Z} (ho : IsOpen U) (hu : x ∈ U) :
      f x ∈ closure (core U) := by
    rw [mem_closure_iff]
    intro W hw hW
    by_contra hn
    have cover : ∀ y, ∃ z ∈ K ∩ (U ∩ f ⁻¹' W)ᶜ, f z = y := by
      intro y
      by_cases hy : y ∈ W
      · have h : y ∈ f '' (K ∩ Uᶜ) := by
          by_contra h
          exact hn ⟨y,hy,h⟩
        obtain ⟨z,⟨hz,hzu⟩,e⟩ := h
        exact ⟨z,⟨hz,fun h => hzu h.1⟩,e⟩
      · obtain ⟨z,hz,e⟩ := surj y
        exact ⟨z,⟨hz,fun h => hy (e ▸ (show f z ∈ W from h.2))⟩,e⟩
    have sub : K ⊆ K ∩ (U ∩ f ⁻¹' W)ᶜ :=
      hK.2 ⟨closed.inter (ho.inter (hw.preimage hf)).isClosed_compl,cover⟩ Set.inter_subset_left
    exact (sub hx).2 ⟨hu,hW⟩
  let g : K → Y := fun x => f x.val
  have inj : Function.Injective g := by
    intro x z e
    apply Subtype.ext
    by_contra h
    obtain ⟨U,V,hu,hv,hx,hz,hd⟩ := t2_separation h
    have dis : Disjoint (core U) (core V) := by
      rw [Set.disjoint_left]
      intro y h₁ h₂
      obtain ⟨p,hp,ep⟩ := surj y
      have a : p ∈ U := by
        by_contra hn
        exact h₁ ⟨p,⟨hp,hn⟩,ep⟩
      exact h₂ ⟨p,⟨hp,Set.disjoint_left.mp hd a⟩,ep⟩
    have d := (dis.closure_left (opened V hv)).closure_right (extreme _ (opened U hu))
    have k : g x ∈ closure (core U) := near x.property hu hx
    rw [e] at k
    exact Set.disjoint_left.mp d k (near z.property hv hz)
  have sg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx,e⟩ := surj y
    exact ⟨⟨x,hx⟩,e⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp closed.isCompact
  let e := Equiv.ofBijective g ⟨inj,sg⟩
  have he : Continuous e := hf.comp continuous_subtype_val
  exact ⟨fun y => (e.symm y).val, he.continuous_symm_of_equiv_compact_to_t2.subtype_val,
    fun y => e.apply_symm_apply y⟩

end Stonean

section ComplexDirections

universe u v

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {O : Type v} [NormedAddCommGroup O] [NormedSpace ℝ O] [ProperSpace O]

/-- A polar factor in any prescribed closed real subspace, including the
imaginary subspace. A zero of the field imposes no direction there. -/
theorem polar (extreme : ∀ U : Set Y, IsOpen U → IsOpen (closure U))
    (D : Submodule ℝ O) (hd : IsClosed (D : Set O)) (e : O) (he : ‖e‖ = 1) (hed : e ∈ D)
    {x : Y → O} (hx : Continuous x) (hxd : ∀ p, x p ∈ D) :
    ∃ u : Y → O, Continuous u ∧ ∀ p, ‖u p‖ = 1 ∧ u p ∈ D ∧ x p = ‖x p‖ • u p := by
  have hk := (isCompact_sphere (0 : O) 1).inter_right hd
  have point (p : Y) : ∃ w ∈ Metric.sphere (0 : O) 1 ∩ (D : Set O),
      x p = ‖x p‖ • w := by
    by_cases h : x p = 0
    · exact ⟨e,⟨by simpa [Metric.mem_sphere] using he,hed⟩,by simp [h]⟩
    have k := norm_ne_zero_iff.mpr h
    refine ⟨‖x p‖⁻¹ • x p, ⟨?_, D.smul_mem _ (hxd p)⟩, (smul_inv_smul₀ k _).symm⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ k]
  obtain ⟨u,hu,h⟩ := selectCompact (stoneanProjective extreme) hk
    (fun p w => x p = ‖x p‖ • w)
    (isClosed_eq (hx.comp continuous_fst) ((hx.comp continuous_fst).norm.smul continuous_snd))
    point
  exact ⟨u,hu,fun p => ⟨by simpa [Metric.mem_sphere] using (h p).1.1,
    (h p).1.2,(h p).2⟩⟩

variable [MulOneClass O] [StarMul O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

/-- The composition algebra laws used in the complex corner construction. -/
structure Composition (O : Type*) [NormedAddCommGroup O] [NormedSpace ℝ O]
    [MulOneClass O] [StarMul O] where
  re : O →L[ℝ] ℝ
  realOne : re 1 = 1
  unit : ‖(1 : O)‖ = 1
  imaginary : ∃ j : O, ‖j‖ = 1 ∧ re j = 0
  conjugate : ∀ x : O, star x = (2 * re x) • (1 : O) - x
  normSquare : ∀ x : O, x * star x = (‖x‖ ^ 2) • (1 : O)
  alternative : ∀ x y : O, x * (x * y) = x * x * y
  leftSub : ∀ x y z : O, (x-y) * z = x*z - y*z
  rightSub : ∀ x y z : O, x * (y-z) = x*y - x*z

namespace Composition

variable (C : Composition O)

omit [ProperSpace O] in
include C in
theorem cancel {u : O} (hu : ‖u‖ = 1) (y : O) : u * (star u * y) = y := by
  have k : u * (star u * y) = (u * star u) * y := by
    rw [C.conjugate, C.leftSub, smul_mul_assoc, one_mul, C.rightSub, mul_smul_comm,
      C.alternative, C.rightSub, mul_smul_comm, mul_one, C.leftSub, smul_mul_assoc]
  rw [k, C.normSquare, hu, one_pow, one_smul, one_mul]

omit [ProperSpace O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem imaginaryUnit {j : O} (hj : ‖j‖ = 1) (h : C.re j = 0) :
    star j = -j ∧ j * j = -(1 : O) := by
  have k : star j = -j := by rw [C.conjugate, h, mul_zero, zero_smul, zero_sub]
  have s := C.normSquare j
  have m : j * (0 : O) = 0 := by
    have t := C.rightSub j 0 0
    simpa using t
  rw [k, hj, one_pow, one_smul, ← zero_sub j, C.rightSub, m, zero_sub] at s
  exact ⟨k, neg_eq_iff_eq_neg.mp s⟩

variable [ContinuousMul O] [ContinuousStar O]

include C in
/-- A single moving complex line contains both directions. The imaginary
axis is chosen only after rotating the second field by the first phase. -/
theorem complexPair (extreme : ∀ U : Set Y, IsOpen U → IsOpen (closure U))
    {x y : Y → O} (hx : Continuous x) (hy : Continuous y) :
    ∃ (u j : Y → O) (a b : Y → ℝ), Continuous u ∧ Continuous j ∧
      Continuous a ∧ Continuous b ∧ ∀ p, ‖u p‖ = 1 ∧ ‖j p‖ = 1 ∧
        star (j p) = -j p ∧ j p * j p = -(1 : O) ∧
        x p = ‖x p‖ • u p ∧ y p = u p * (a p • (1 : O) + b p • j p) := by
  obtain ⟨u,hu,eu⟩ := polar extreme (⊤ : Submodule ℝ O) (by simp) 1 C.unit
    (by simp) hx (by simp)
  let z := fun p => star (u p) * y p
  let a := fun p => C.re (z p)
  let q := fun p => z p - a p • (1 : O)
  have hz : Continuous z := hu.star.mul hy
  have ha : Continuous a := C.re.continuous.comp hz
  have hq : Continuous q := hz.sub (ha.smul continuous_const)
  have hqk (p : Y) : q p ∈ LinearMap.ker C.re.toLinearMap := by
    change C.re (z p - C.re (z p) • (1 : O)) = 0
    rw [map_sub, map_smul, C.realOne, smul_eq_mul, mul_one, sub_self]
  obtain ⟨e,he,hek⟩ := C.imaginary
  obtain ⟨j,hj,ej⟩ := polar extreme (LinearMap.ker C.re.toLinearMap)
    (isClosed_eq C.re.continuous (continuous_const (y := (0 : ℝ)))) e he hek hq hqk
  refine ⟨u,j,a,fun p => ‖q p‖,hu,hj,ha,hq.norm,fun p => ?_⟩
  obtain ⟨hj₁,hj₂,hj₃⟩ := ej p
  obtain ⟨k,l⟩ := C.imaginaryUnit hj₁ hj₂
  refine ⟨(eu p).1,hj₁,k,l,(eu p).2.2,?_⟩
  rw [← hj₃, show a p • (1 : O) + q p = z p by unfold q; abel]
  exact (C.cancel (eu p).1 (y p)).symm

end Composition
end ComplexDirections

section Idempotents

variable {O : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O]
  [MulOneClass O] [StarMul O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

/-- Extract the three row and three edge equations from an actual Hermitian
matrix square. Matrix multiplication here does not require associativity. -/
theorem projectionRowsOfMatrix (C : Composition O) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {P : Matrix (Fin 3) (Fin 3) O} (h : P.IsHermitian) (sq : P * P = P)
    {a b c : ℝ} (ha : P 0 0 = a • (1 : O)) (hb : P 1 1 = b • (1 : O))
    (hc : P 2 2 = c • (1 : O)) : ProjectionRows a b c (P 1 2) (P 2 0) (P 0 1) := by
  have e (i j : Fin 3) :
      P i 0 * P 0 j + P i 1 * P 1 j + P i 2 * P 2 j = P i j := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_three] using
      congrArg (fun Q : Matrix (Fin 3) (Fin 3) O => Q i j) sq
  have diag (d : ℝ) : (d • (1 : O)) * (d • (1 : O)) = d ^ 2 • (1 : O) := by
    rw [smul_mul_assoc, one_mul, smul_smul, pow_two]
  have q (x : O) : star x * x = ‖x‖ ^ 2 • (1 : O) := by
    simpa only [star_star, ns] using C.normSquare (star x)
  have r (t : ℝ) : C.re (t • (1 : O)) = t := by
    rw [map_smul, C.realOne, smul_eq_mul, mul_one]
  have k₁ := e 0 0
  have k₂ := e 1 1
  have k₃ := e 2 2
  rw [ha, diag, ← h.apply 1 0, ← h.apply 0 2, C.normSquare, q] at k₁
  rw [hb, diag, ← h.apply 1 0, ← h.apply 2 1, q, C.normSquare] at k₂
  rw [hc, diag, ← h.apply 0 2, ← h.apply 2 1, C.normSquare, q] at k₃
  have t₁ := congrArg C.re k₁
  have t₂ := congrArg C.re k₂
  have t₃ := congrArg C.re k₃
  simp only [map_add, r] at t₁ t₂ t₃
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have t := e 1 2
    rw [hb,hc,← h.apply 1 0,← h.apply 0 2,smul_mul_assoc,one_mul,mul_smul_comm,mul_one] at t
    rw [sub_smul, sub_smul, one_smul]
    linear_combination (norm := abel) -t
  · have t := e 2 0
    rw [hc,ha,← h.apply 2 1,← h.apply 1 0,smul_mul_assoc,one_mul,mul_smul_comm,mul_one] at t
    rw [sub_smul, sub_smul, one_smul]
    linear_combination (norm := abel) -t
  · have t := e 0 1
    rw [ha,hb,← h.apply 0 2,← h.apply 2 1,smul_mul_assoc,one_mul,mul_smul_comm,mul_one] at t
    rw [sub_smul, sub_smul, one_smul]
    linear_combination (norm := abel) -t

end Idempotents

section MatrixFields

universe u v

variable {O : Type v} [NormedAddCommGroup O] [NormedSpace ℝ O]
  [MulOneClass O] [StarMul O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

omit [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem Composition.real_of_fixed (C : Composition O) {x : O} (hx : star x = x) :
    x = C.re x • (1 : O) := by
  have h := C.conjugate x
  rw [hx, eq_sub_iff_add_eq, ← two_smul ℝ, mul_smul] at h
  exact smul_right_injective O (by norm_num : (2 : ℝ) ≠ 0) h

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [StarModule ℝ O] [ProperSpace O] [ContinuousMul O] [ContinuousStar O]

theorem matrixFrame (C : Composition O)
    (extreme : ∀ U : Set Y, IsOpen U → IsOpen (closure U))
    (nm : ∀ x y : O, ‖x * y‖ = ‖x‖ * ‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {P : Y → Matrix (Fin 3) (Fin 3) O} (hc : ∀ i j, Continuous fun p => P p i j)
    (h : ∀ p, (P p).IsHermitian) (sq : ∀ p, P p * P p = P p) :
    ∃ g : Y → FrameData O, Continuous g ∧ ∀ p,
      g p ∈ frameSet O ∧ InFrame (P p 1 2) (P p 2 0) (P p 0 1) (g p) := by
  apply continuousFrame (stoneanProjective extreme) C.unit nm ns (hc 1 2) (hc 2 0) (hc 0 1)
  intro p
  exact ⟨_,_,_,projectionRowsOfMatrix C ns (h p) (sq p)
    (C.real_of_fixed ((h p).apply 0 0)) (C.real_of_fixed ((h p).apply 1 1))
    (C.real_of_fixed ((h p).apply 2 2))⟩

end MatrixFields

/-! All associative calculations below take place inside the algebra generated
by the two phases, never in the ambient octonion algebra. -/

section Transport

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

theorem liftStar {j : A} (hj : j * j = -1) (hs : star j = -j) (z : ℂ) :
    Complex.liftAux j hj (star z) = star (Complex.liftAux j hj z) := by
  rw [Complex.liftAux_apply, Complex.liftAux_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Algebra.algebraMap_eq_smul_one,
    star_add, star_smul, star_smul, hs, star_one, star_trivial, star_trivial,
    neg_smul, smul_neg]

variable {K ι : Type*} [Field K] [StarRing K] [Algebra ℝ K]

/-- Diagonal phase transport of a scalar matrix in a two-generator algebra. -/
def transport (σ : K →ₐ[ℝ] A) (u : ι → A) (M : Matrix ι ι K) : Matrix ι ι A :=
  Matrix.of fun i j => (u i * σ (M i j)) * star (u j)

namespace transport

variable (σ : K →ₐ[ℝ] A) (u : ι → A)

omit [StarModule ℝ A] [StarRing K] in
theorem add (M N : Matrix ι ι K) :
    transport σ u (M + N) = transport σ u M + transport σ u N := by
  ext i j
  simp only [transport, Matrix.of_apply, Matrix.add_apply, map_add, mul_add, add_mul]

omit [StarModule ℝ A] [StarRing K] in
theorem smul (r : ℝ) (M : Matrix ι ι K) :
    transport σ u (r • M) = r • transport σ u M := by
  ext i j
  simp only [transport, Matrix.of_apply, Matrix.smul_apply, map_smul, mul_smul_comm, smul_mul_assoc]

omit [StarModule ℝ A] [StarRing K] in
theorem mul [Fintype ι] (hu : ∀ i, star (u i) * u i = 1) (M N : Matrix ι ι K) :
    transport σ u (M * N) = transport σ u M * transport σ u N := by
  ext i j
  simp only [transport, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc]
  rw [← mul_assoc (star (u k)) (u k), hu, one_mul]

omit [StarModule ℝ A] in
theorem hermitian (hσ : ∀ r, σ (star r) = star (σ r))
    {M : Matrix ι ι K} (h : M.IsHermitian) : (transport σ u M).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, transport, Matrix.of_apply, star_mul, star_star,
    ← hσ, h.apply, mul_assoc]

omit [StarModule ℝ A] [StarRing K] in
theorem injective [Nontrivial A] (hu : ∀ i, star (u i) * u i = 1) :
    Function.Injective (transport σ u) := by
  intro M N h
  ext i j
  have e := congrArg (fun B : Matrix ι ι A => star (u i) * B i j * u j) h
  simp only [transport, Matrix.of_apply, ← mul_assoc, hu, one_mul] at e
  rw [mul_assoc, mul_assoc (σ (N i j)), hu, mul_one, mul_one] at e
  exact σ.injective e

omit [StarModule ℝ A] [StarRing K] in
theorem diagonal (hu : ∀ i, u i * star (u i) = 1)
    (M : Matrix ι ι K) (i : ι) {r : ℝ} (h : M i i = algebraMap ℝ K r) :
    transport σ u M i i = r • (1 : A) := by
  rw [transport, Matrix.of_apply, h, σ.commutes, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, smul_mul_assoc, hu]

omit [StarModule ℝ A] [StarRing K] in
theorem jordan [Fintype ι] (hu : ∀ i, star (u i) * u i = 1) (M N : Matrix ι ι K) :
    transport σ u ((1/2 : ℝ) • (M * N + N * M)) =
      (1/2 : ℝ) • (transport σ u M * transport σ u N +
        transport σ u N * transport σ u M) := by
  rw [smul, add, mul σ u hu, mul σ u hu]

end transport
end Transport

section Center

variable {R : Type*} [Ring R] [Algebra ℝ R] [TopologicalSpace R] [T2Space R]

/-- Separate continuity at the central projection suffices in the weak topology. -/
theorem centralClosure (J : Submodule ℝ R) {p : R} (hp : p * p = p)
    (hl : Continuous fun x => p * x) (hr : Continuous fun x => x * p) :
    (∀ x ∈ J, p * (p * x + x * p) + (p * x + x * p) * p =
      (p * x + x * p) + (p * x + x * p)) ↔
    ∀ x ∈ closure (↑(Submodule.span ℝ (words J)) : Set R), Commute p x := by
  constructor
  · intro h x hx
    refine (isClosed_eq hl hr).closure_subset_iff.mpr ?_ hx
    intro y hy
    change Commute p y
    change y ∈ Submodule.span ℝ (words J) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,hw,rfl⟩ := hy
      exact Commute.list_prod_right w p (fun z hz => (central_iff hp).mp (h z (hw z hz)))
    | zero => exact Commute.zero_right _
    | add _ _ _ _ h k => exact h.add_right k
    | smul a _ _ h => exact h.smul_right a
  · intro h x hx
    exact (central_iff hp).mpr (h _ (subset_closure (Submodule.subset_span
      (show x ∈ words J from ⟨[x],by simpa,by simp⟩))))

end Center

section Swap

variable {R : Type*} [Ring R] [StarRing R]

/-- The real matrix flip lies in the self-adjoint part and exchanges the
two corners. It squares to the central support unit, not necessarily to one. -/
theorem cornerFlip {v : R} (hv : v * v = 0) (hi : v * star v * v = v) :
    let p := v * star v
    let q := star v * v
    let s := v + star v
    star s = s ∧ s * s = p + q ∧ s * p * s = q ∧ s * q * s = p := by
  have hs : star v * star v = 0 := by simpa using congrArg star hv
  have ht : star v * v * star v = star v := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star hi
  have l : (v + star v) * (v * star v) = star v := by
    rw [add_mul, ← mul_assoc, hv, zero_mul, zero_add, ← mul_assoc, ht]
  have r : (v + star v) * (star v * v) = v := by
    rw [add_mul, ← mul_assoc, hi, ← mul_assoc, hs, zero_mul, add_zero]
  dsimp only
  refine ⟨by rw [star_add,star_star,add_comm], ?_, ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, hv, hs, zero_add, add_zero]
  · rw [l, mul_add, hs, add_zero]
  · rw [r, mul_add, hv, zero_add]

end Swap

namespace Spin

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinates are doubled, so the identity is (2,0). -/
noncomputable def product (p q : ℝ × H) : ℝ × H :=
  ((p.1 * q.1 + ⟪p.2, q.2⟫) / 2, (1/2 : ℝ) • (p.1 • q.2 + q.1 • p.2))

def Proj (p : ℝ × H) : Prop := product p p = p

noncomputable def spike (r : ℝ) : ℝ := if r = 1 then 1 else if r = -1 then -1 else 0

noncomputable def charge (e : H) (p : ℝ × H) : ℝ := spike ⟪p.2, e⟫

theorem bounded (e : H) (p : ℝ × H) : |charge e p| ≤ 1 := by
  unfold charge spike
  split_ifs <;> norm_num

theorem classify {p : ℝ × H} (h : Proj p) :
    p = 0 ∨ p = (2,0) ∨ (p.1 = 1 ∧ ‖p.2‖ = 1) := by
  have a : (p.1 * p.1 + ⟪p.2,p.2⟫) / 2 = p.1 := congrArg Prod.fst h
  have b : (1/2 : ℝ) • (p.1 • p.2 + p.1 • p.2) = p.2 := congrArg Prod.snd h
  rw [real_inner_self_eq_norm_sq] at a
  by_cases hx : p.2 = 0
  · rw [hx,norm_zero] at a
    have k : p.1 * (p.1 - 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp k with h₁ | h₂
    · exact Or.inl (Prod.ext h₁ hx)
    · exact Or.inr (Or.inl (Prod.ext (sub_eq_zero.mp h₂) hx))
  · rw [← add_smul, smul_smul] at b
    have t : (1/2 : ℝ) * (p.1+p.1) = 1 :=
      smul_left_injective ℝ hx (b.trans (one_smul ℝ p.2).symm)
    have k : p.1 = 1 := by linarith
    rw [k] at a
    exact Or.inr (Or.inr ⟨k,by nlinarith [norm_nonneg p.2]⟩)

theorem ofUnit {x : H} (h : ⟪x,x⟫ = 1) : Proj ((1 : ℝ),x) := by
  unfold Proj product
  apply Prod.ext
  · norm_num [h]
  · simp only [one_smul, ← two_smul ℝ, smul_smul]
    norm_num

theorem exactAdd (e : H) {p q : ℝ × H} (hp : Proj p) (hq : Proj q)
    (h : product p q = 0) : charge e (p + q) = charge e p + charge e q := by
  have z : spike 0 = 0 := by norm_num [spike]
  by_cases a : p.2 = 0
  · simp [charge,a,z]
  by_cases b : q.2 = 0
  · simp [charge,b,z]
  have one {r : ℝ × H} (hr : Proj r) (hne : r.2 ≠ 0) : r.1 = 1 := by
    rcases classify hr with h | h | h
    · exact (hne (by rw [h]; rfl)).elim
    · exact (hne (by rw [h])).elim
    · exact h.1
  have k : (1/2 : ℝ) • (p.1 • q.2 + q.1 • p.2) = 0 := congrArg Prod.snd h
  rw [one hp a, one hq b, one_smul, one_smul] at k
  have m := (smul_eq_zero.mp k).resolve_left (by norm_num)
  have n : q.2 = -p.2 := eq_neg_of_add_eq_zero_left m
  simp only [charge, Prod.snd_add, n, add_neg_cancel, inner_zero_left, inner_neg_left, z]
  unfold spike
  simp only [neg_eq_iff_eq_neg, neg_neg]
  split_ifs <;> norm_num
  all_goals linarith

/-- Four projections already force a positive uniform error, even for
algebraic linear maps. -/
theorem lowerBound {e f : H} (he : ⟪e,e⟫ = 1) (hf : ⟪f,f⟫ = 1)
    (ho : ⟪e,f⟫ = 0) (L : (ℝ × H) →ₗ[ℝ] ℝ) {δ : ℝ}
    (h : ∀ p, Proj p → |charge e p - L p| ≤ δ) : 3/10 ≤ δ := by
  let x := (3/5 : ℝ) • e + (4/5 : ℝ) • f
  let y := (3/5 : ℝ) • e - (4/5 : ℝ) • f
  have oh : ⟪f,e⟫ = 0 := by rw [real_inner_comm, ho]
  have hx : ⟪x,x⟫ = 1 := by
    norm_num [x,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,he,hf,ho,oh]
  have hy : ⟪y,y⟫ = 1 := by
    norm_num [y,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,he,hf,ho,oh]
  have rel : (5 : ℝ) • ((1 : ℝ),x) + (5 : ℝ) • ((1 : ℝ),y) =
      (8 : ℝ) • ((1 : ℝ),e) + (2 : ℝ) • ((1 : ℝ),-e) := by
    apply Prod.ext
    · norm_num
    · simp only [Prod.snd_add, Prod.smul_snd, x, y, smul_add, smul_sub, smul_neg, smul_smul]
      module
  have a := abs_le.mp (h _ (ofUnit he))
  have b := abs_le.mp (h _ (ofUnit (show ⟪-e,-e⟫ = 1 by simp [he])))
  have c := abs_le.mp (h _ (ofUnit hx))
  have d := abs_le.mp (h _ (ofUnit hy))
  have xe : ⟪x,e⟫ = 3/5 := by
    norm_num [x,inner_add_left,real_inner_smul_left,he,oh]
  have ye : ⟪y,e⟫ = 3/5 := by
    norm_num [y,inner_sub_left,real_inner_smul_left,he,oh]
  norm_num [charge,spike,he,xe,ye] at a b c d
  have eq := congrArg L rel
  simp only [map_add,map_smul,smul_eq_mul] at eq
  linarith

theorem counterexample {e f : H} (he : ⟪e,e⟫ = 1) (hf : ⟪f,f⟫ = 1)
    (ho : ⟪e,f⟫ = 0) :
    (∀ p, |charge e p| ≤ 1) ∧
    (∀ p q, Proj p → Proj q → product p q = 0 → charge e (p+q) = charge e p + charge e q) ∧
    ¬ ∃ L : (ℝ × H) →ₗ[ℝ] ℝ, ∀ p, Proj p → charge e p = L p := by
  refine ⟨bounded e, fun _ _ => exactAdd e, ?_⟩
  rintro ⟨L,hL⟩
  have k := lowerBound he hf ho L (δ := 0) (fun p hp => by simp [hL p hp])
  norm_num at k

end Spin

section Coordinates

variable {Y V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Eight real coordinates arranged into four pairs. The norm is the
supremum of the Euclidean fibre norms, not the coordinate maximum. -/
structure PlaneCoordinates (Y V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  coord : Y → Fin 4 → Fin 2 → V →ₗ[ℝ] ℝ
  plane : Fin 4 → V →L[ℝ] V
  cut : ∀ p i j k x, coord p i j (plane k x) = if k = i then coord p i j x else 0
  normTest : ∀ x r, 0 ≤ r → (‖x‖ ≤ r ↔
    ∀ p, ∑ i, ∑ j, (coord p i j x)^2 ≤ r^2)

namespace PlaneCoordinates

variable (A : PlaneCoordinates Y V)

theorem mask (s : Finset (Fin 4)) (x : V) (p : Y) (i : Fin 4) (j : Fin 2) :
    A.coord p i j (∑ k ∈ s, A.plane k x) =
      if i ∈ s then A.coord p i j x else 0 := by
  rw [map_sum]
  simp [A.cut]

theorem contract (s : Finset (Fin 4)) (x : V) : ‖∑ k ∈ s, A.plane k x‖ ≤ ‖x‖ := by
  refine (A.normTest _ _ (norm_nonneg x)).mpr fun p => ?_
  refine le_trans ?_ ((A.normTest x _ (norm_nonneg x)).mp le_rfl p)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [A.mask]
  split
  · exact le_rfl
  · simpa using sq_nonneg (A.coord p i j x)

theorem recombine (x : V) : (∑ i, A.plane i x) = x := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply (A.normTest _ 0 le_rfl).mpr
  intro p
  simp [map_sub, A.mask]

theorem split (x : V) : A.plane 0 x + A.plane 1 x + (A.plane 2 x + A.plane 3 x) = x := by
  simpa only [Fin.sum_univ_four, add_assoc] using A.recombine x

theorem small (i : Fin 4) (x : V) : ‖A.plane i x‖ ≤ ‖x‖ := by
  simpa using A.contract {i} x

theorem two {i j : Fin 4} (h : i ≠ j) (x : V) :
    ‖A.plane i x + A.plane j x‖ ≤ ‖x‖ := by
  simpa [h] using A.contract {i,j} x

/-- A moving linear chart covering two inputs automatically covers their
sum. The same chart type works for each fixed coordinate pair. -/
def cover (μ F : E → ℝ) (X : V →L[ℝ] E) (c : ℝ)
    (models : Set (Submodule ℝ V)) (projections : Submodule ℝ V → Set E)
    (fit : ∀ M ∈ models, ∃ L, Fits μ (projections M) c L)
    (layers : ∀ M ∈ models, ∀ x ∈ M, Layers μ (projections M) (X x) (F (X x)) (2 * ‖x‖))
    (pair : ∀ x y : V, ∃ M ∈ models, x ∈ M ∧ y ∈ M)
    (axes : ∀ i, ∃ M ∈ models, ∀ x, A.plane i x ∈ M) : PlaneCover μ F X c where
  models := projections '' models
  localFit := by
    rintro _ ⟨M,hM,rfl⟩
    exact fit M hM
  moving := by
    intro x y
    obtain ⟨M,hM,hx,hy⟩ := pair x y
    refine ⟨projections M,⟨M,hM,rfl⟩,fun z hz => layers M hM z ?_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact M.add_mem hx hy
  plane := A.plane
  fixed := by
    intro i
    obtain ⟨M,hM,hm⟩ := axes i
    exact ⟨projections M,⟨M,hM,rfl⟩,fun x => layers M hM _ (hm x)⟩
  split := A.split
  small := A.small
  left := A.two (by decide)
  right := A.two (by decide)

end PlaneCoordinates
end Coordinates


end EMG.Jordan
