import EffectiveMackeyGleason.TightFieldSteps
import Mathlib.Analysis.InnerProductSpace.Projection

noncomputable section
namespace EMG.TightField
open scoped RealInnerProductSpace
open Real
open SharpField (Step chord)

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem common_normal [FiniteDimensional ℝ E] (dim : 3 ≤ Module.finrank ℝ E) (x y : E) :
    ∃ n : E, ⟪n,n⟫ = 1 ∧ ⟪x,n⟫ = 0 ∧ ⟪y,n⟫ = 0 := by
  let b : Bool → E := fun i => if i then x else y
  let K := Submodule.span ℝ (Set.range b)
  have hk : Module.finrank ℝ K ≤ 2 := by
    simpa only [Fintype.card_bool] using (finrank_range_le_card (R := ℝ) b)
  haveI : Nontrivial Kᗮ := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    have := K.finrank_add_finrank_orthogonal
    omega
  obtain ⟨v,hv⟩ : ∃ v : Kᗮ, v ≠ 0 := exists_ne 0
  have hp : 0 < ‖(v : E)‖ := norm_pos_iff.mpr fun e => hv (Submodule.coe_eq_zero.mp e)
  have h (i) : ⟪b i,(v : E)⟫ = 0 := v.property _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨‖(v : E)‖⁻¹ • (v : E),?_,?_,?_⟩
  · rw [real_inner_self_eq_norm_mul_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne',one_mul]
  · rw [real_inner_smul_right,show ⟪x,(v : E)⟫ = 0 from h true,mul_zero]
  · rw [real_inner_smul_right,show ⟪y,(v : E)⟫ = 0 from h false,mul_zero]

/-- No regularity of the index set is needed for pointwise sections. -/
abbrev UnitField (Ω E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {x : Ω → E // ∀ w, ⟪x w,x w⟫ = 1}

def Angle (x y : UnitField Ω E) (a : ℝ) := ∀ w, ⟪x.val w,y.val w⟫ = a

def InPlane (x z y : UnitField Ω E) : Prop :=
  ∃ a b : ℝ, y.val = a • x.val + b • z.val

abbrev Circle (x z : UnitField Ω E) := {y // InPlane x z y}

theorem field_bridge [FiniteDimensional ℝ E] (dim : 3 ≤ Module.finrank ℝ E)
    (x r : UnitField Ω E) {a : ℝ} (ha : 0 < a)
    (near : ∀ w, 2*a^2-1 ≤ ⟪x.val w,r.val w⟫) :
    ∃ z, Angle x z a ∧ Angle z r a := by
  have point (w) : ∃ z : E, ⟪z,z⟫ = 1 ∧ ⟪x.val w,z⟫ = a ∧ ⟪z,r.val w⟫ = a := by
    obtain ⟨n,hn,hx,hr⟩ := common_normal dim (x.val w) (r.val w)
    exact SharpField.bridge (x.property w) (r.property w) hn hx hr
      (by nlinarith [near w]) (near w)
  choose z hz hx hr using point
  exact ⟨⟨z,hz⟩,hx,hr⟩

theorem field_direction {x z : UnitField Ω E} {a b : ℝ} (ang : Angle x z a)
    (ha : a < 1) (hb : 0 < b) :
    ∃ y : Circle x z, x.val = b • z.val + chord a b • y.val.val := by
  choose y hy eq using fun w =>
    SharpField.residual_direction (x.property w) (z.property w) (ang w) ha hb
  have he : x.val = b • z.val + chord a b • y := funext eq
  have hc := SharpField.chord_pos ha hb
  refine ⟨⟨⟨y,hy⟩, (chord a b)⁻¹,-((chord a b)⁻¹*b),?_⟩,he⟩
  change y = _
  rw [he,smul_add,smul_smul,inv_smul_smul₀ hc.ne',neg_smul]
  abel

variable {W Y I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Spectrum W} {A : Spectrum Y}
  {C : Basis S A I} {R : UnitField Ω E → W × W} {h : W → ℝ} {e H a b : ℝ}

def sides (R : UnitField Ω E → W × W) (x z : UnitField Ω E) :
    Bool × Circle x z → W := fun p => if p.1 then (R p.2.val).1 else (R p.2.val).2

def BlochCopies (R : UnitField Ω E → W × W) (h : W → ℝ) (H e : ℝ) : Prop :=
  ∀ x z, Angle x z 0.88807 → SharpScalar.Relation (I := Fin 4 ⊕ Fin 4)
    (sides R x z) (h ∘ sides R x z) (H*e)

theorem bloch_step (s : BlochCopies R h H e) (L : (Ω → E) →ₗ[ℝ] W)
    (diff : ∀ x, (R x).1 - (R x).2 = L x.val)
    {x z} (ang : Angle x z 0.88807) (hb : 0 < b) :
    Step (Odd h ∘ R) x z b (chord 0.88807 b) H e := by
  let D : Circle x z → W := fun y => L y.val.val
  let X : Circle x z := ⟨x,1,0,by simp⟩
  let Z : Circle x z := ⟨z,0,1,by simp⟩
  obtain ⟨y,eq⟩ := field_direction ang (by norm_num) hb
  have r : SharpScalar.Relation (I := Fin 4) D (fun v => Odd h (R v.val)) (H*e) :=
    SharpField.bloch_relation (s x z ang) (fun v => (true,v)) (fun v => (false,v))
      (fun v => diff v.val)
  have repr : D X = b • D Z + chord 0.88807 b • D y := by
    change L x.val = b • L z.val + chord 0.88807 b • L y.val.val
    rw [eq,map_add,map_smul,map_smul]
  obtain ⟨p,q,l,t,c,v⟩ := SharpField.direction_step r hb.le repr
  exact ⟨p.val,q.val,l,t,c,v⟩

theorem bloch_steps [FiniteDimensional ℝ E] (dim : 3 ≤ Module.finrank ℝ E) (i : Branch)
    (s : BlochCopies R h i.complexH e) (L : (Ω → E) →ₗ[ℝ] W)
    (diff : ∀ x, (R x).1 - (R x).2 = L x.val)
    (axis : ∀ x : UnitField Ω E, ∃ r, Axis C (R r) ∧ ∀ w, 1/√3 ≤ ⟪x.val w,r.val w⟫) :
    BlochSteps C R i h e := by
  intro x
  obtain ⟨r,hr,near⟩ := axis x
  obtain ⟨z,hx,hz⟩ := field_bridge dim x r (a := 0.88807) (by norm_num)
    (fun w => SharpField.bloch_angle.le.trans (near w))
  exact ⟨z,r,bloch_step s L diff hx (by cases i <;> norm_num [Branch.blochB]),
    bloch_step s L diff hz (by cases i <;> norm_num [Branch.blochD]),hr⟩

end EMG.TightField
