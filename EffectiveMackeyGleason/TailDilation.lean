import EffectiveMackeyGleason.TailFit
import EffectiveMackeyGleason.TailRouting
import EffectiveMackeyGleason.TailGram
import Mathlib.Analysis.Convex.Function

noncomputable section
namespace EMG.Tail
variable {X Y D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  [Module ℝ D] [OrderedSMul ℝ D] {S : Spectrum X}

/-- Only two simultaneous lifts are used. A prescribed lift may be either
the first child or the parent. No simultaneous alignment of two tails
is needed. -/
structure Dilation (S : Spectrum X) (D : Type*) [AddCommGroup D] [PartialOrder D]
    [Module ℝ D] where
  read : X →ₗ[ℝ] D
  unit : D
  good : X → Prop
  proj : ∀ p, good p → S.proj p
  single : ∀ a, 0 ≤ a → a ≤ unit → ∃ p, good p ∧ read p = a
  lift : ∀ a b c, 0 ≤ a → 0 ≤ b → a+b ≤ unit → 0 ≤ c → c ≤ a+b →
    ∀ p, good p → ∀ parent : Bool, read p = (if parent then c else a) →
    ∃ u v w r, good u ∧ good v ∧ good w ∧ S.proj r ∧
      read u = a ∧ read v = b ∧ read w = c ∧ S.orth u v ∧ S.orth w r ∧
      w+r = u+v ∧ (if parent then w else u) = p

def halfCell (cell : Y → D) (x : Y) := (2:ℝ)⁻¹ • cell x

structure Effects (H : Dilation S D) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  cell : Y → D
  convex : ConvexOn ℝ Set.univ cell
  positive : ∀ x, 0 ≤ cell x
  bounded : ∀ x, ‖x‖ ≤ 1 → cell x ≤ H.unit
  axis : D →ₗ[ℝ] D
  constant : ∀ x, axis (cell x) = axis (cell 0)
  entry : D →ₗ[ℝ] Y
  linear : ∀ x, entry (cell x) = x
  null : X → Prop
  invisible : ∀ p, S.proj p → axis (H.read p) = 0 → null p
  vertical : ∀ p, H.good p → H.read p = halfCell cell 0 → null p
  flip : X → X
  reflect : ∀ p x, H.good p → H.read p = halfCell cell x →
    H.good (flip p) ∧ H.read (flip p) = halfCell cell (-x)
  separate : ∀ p, S.proj p → entry (H.read p) = 0 →
    ∃ a b, S.proj a ∧ S.proj b ∧ S.orth a b ∧ null a ∧ null b ∧ p = a+b
  opposite : ∀ p q x, H.good p → H.good q → ‖x‖ ≤ 1 →
    H.read p = halfCell cell x → H.read q = halfCell cell x →
    ∃ r, S.proj r ∧ S.orth p r ∧ S.orth q r ∧ entry (H.read r) = -((2:ℝ)⁻¹ • x)

variable {H : Dilation S D}

theorem lift_pair (E : Effects H Y) {x y : Y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {p : X} (hp : H.good p) (parent : Bool)
    (e : H.read p = (if parent then E.cell (mid x y) else halfCell E.cell x)) :
    ∃ u v w, H.good u ∧ H.good v ∧ H.good w ∧
      H.read u = halfCell E.cell x ∧ H.read v = halfCell E.cell y ∧
      H.read w = E.cell (mid x y) ∧ Exchange S E.null w u v ∧
      (if parent then w else u) = p := by
  have pos (z) : 0 ≤ halfCell E.cell z :=
    smul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) (E.positive z)
  have cap : halfCell E.cell x + halfCell E.cell y ≤ H.unit := by
    unfold halfCell
    have c := add_le_add (smul_le_smul_of_nonneg_left (E.bounded x hx)
      (by norm_num : (0:ℝ) ≤ 2⁻¹)) (smul_le_smul_of_nonneg_left (E.bounded y hy)
      (by norm_num : (0:ℝ) ≤ 2⁻¹))
    rwa [← add_smul,show (2:ℝ)⁻¹+2⁻¹=1 by norm_num,one_smul] at c
  have sub : E.cell (mid x y) ≤ halfCell E.cell x + halfCell E.cell y := by
    unfold mid halfCell
    rw [smul_add]
    exact E.convex.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u,v,w,r,hu,hv,hw,hr,a,b,c,o,s,t,j⟩ :=
    H.lift _ _ _ (pos x) (pos y) cap (E.positive _) sub p hp parent e
  have z := congrArg (E.axis.comp H.read) t
  simp only [map_add,LinearMap.comp_apply,a,b,c,halfCell,map_smul,E.constant] at z
  rw [← add_smul,show (2:ℝ)⁻¹+2⁻¹=1 by norm_num,one_smul] at z
  have nz : E.null r := E.invisible _ hr (add_left_cancel (z.trans (add_zero _).symm))
  exact ⟨u,v,w,hu,hv,hw,a,b,c,⟨H.proj _ hw,H.proj _ hu,H.proj _ hv,o,r,hr,nz,s,t⟩,j⟩

def Effects.chart (E : Effects H Y) : Chart S Y where
  null := E.null
  half := fun x p => ‖x‖ ≤ 1 ∧ H.good p ∧ H.read p = halfCell E.cell x
  full := fun x p => H.good p ∧ H.read p = E.cell x
  proj := fun h => H.proj _ h.2.1
  exists_half := by
    intro x hx
    have pos : 0 ≤ halfCell E.cell x :=
      smul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) (E.positive x)
    have le : halfCell E.cell x ≤ E.cell x := by
      exact smul_le_of_le_one_left (E.positive x) (by norm_num)
    obtain ⟨p,h,e⟩ := H.single _ pos (le.trans (E.bounded x hx))
    exact ⟨p,hx,h,e⟩
  zero := fun h => E.vertical _ h.2.1 h.2.2
  flip := E.flip
  neg := by
    rintro x p ⟨hx,hp,e⟩
    exact ⟨by simpa using hx,E.reflect _ _ hp e⟩
  common := by
    rintro x p q ⟨hx,hp,a⟩ ⟨_,hq,b⟩
    obtain ⟨r,hr,o,s,t⟩ := E.opposite p q x hp hq hx a b
    refine ⟨r,⟨H.proj _ hp,hr,o,E.separate _ (S.sum_proj (H.proj _ hp) hr o) ?_⟩,
      ⟨H.proj _ hq,hr,s,E.separate _ (S.sum_proj (H.proj _ hq) hr s) ?_⟩⟩
    · rw [map_add,map_add,t,a,halfCell,map_smul,E.linear,add_neg_cancel]
    · rw [map_add,map_add,t,b,halfCell,map_smul,E.linear,add_neg_cancel]
  extend := by
    rintro x p ⟨hx,hp,a⟩ y hy
    obtain ⟨u,v,w,_,hv,hw,_,b,c,o,e⟩ := lift_pair E hx hy hp false a
    change u = p at e
    subst u
    exact ⟨v,w,⟨hy,hv,b⟩,⟨hw,c⟩,o⟩
  rotate := by
    rintro x y p hx hy ⟨hp,a⟩
    obtain ⟨u,v,w,hu,hv,_,b,c,_,o,e⟩ := lift_pair E hx hy hp true a
    change w = p at e
    subst w
    exact ⟨u,v,⟨hx,hu,b⟩,⟨hy,hv,c⟩,o⟩

end EMG.Tail
