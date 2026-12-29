import EffectiveMackeyGleason.MackeyGleason
import EffectiveMackeyGleason.Quotient

noncomputable section
namespace EMG.Operator
open Constants
open EMG.Quotient
variable {M : Type*} [CStarAlgebra M]

theorem zero_left {p q : Proj M} (ho : p.val.val*q.val.val = 0)
    (hs : (zeroProj M).val = p.val + q.val) : p = zeroProj M := by
  have e : (0:M) = p.val.val + q.val.val := congrArg Subtype.val hs
  have k := congrArg (fun t : M => p.val.val*t) e
  simp only [mul_zero,mul_add,ho,p.property.2,add_zero] at k
  exact Subtype.ext (Subtype.ext k.symm)

def system (M : Type*) [CStarAlgebra M] : System (Proj M) where
  zero := zeroProj M
  sum p q t := p.val.val*q.val.val = 0 ∧ t.val = p.val+q.val
  empty := ⟨zero_mul _,(zero_add _).symm⟩
  left h := Subtype.ext (h.2.trans (zero_add _))
  right h := Subtype.ext (h.2.trans (add_zero _))
  proper h := zero_left h.1 h.2
  dual f := ∃ φ : sa M →L[ℝ] ℝ, ∀ p, f p = φ p.val
  null := ⟨0,fun _ => rfl⟩
  vanishes := by
    rintro f ⟨φ,hφ⟩
    exact (hφ _).trans (map_zero φ)
  bounded := by
    rintro f ⟨φ,hφ⟩
    refine ⟨‖φ‖,fun p => ?_⟩
    rw [hφ p,← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (projection_unit p.property))
  add := by
    rintro f g ⟨φ,hφ⟩ ⟨ψ,hψ⟩
    exact ⟨φ+ψ,fun p => congrArg₂ (· + ·) (hφ p) (hψ p)⟩
  sub := by
    rintro f g ⟨φ,hφ⟩ ⟨ψ,hψ⟩
    exact ⟨φ-ψ,fun p => congrArg₂ (· - ·) (hφ p) (hψ p)⟩
  exactSum := by
    rintro f p q t ⟨φ,hφ⟩ ⟨_,e⟩
    rw [hφ t,hφ p,hφ q,e,map_add]

theorem quotient_bound {Q : Type*} {U : System Q} (E : Extension (system M) U)
    (w : Model M) (rt : Flow.Family (sa M) capacity)
    (rows : ∀ {f : Proj M → ℝ} {B ε}, Datum f B ε →
      Nonempty (ProperInput (lift w.spectral (readout f)) (c G₁ * ε))) :
    FiniteAt E (infiniteEffective G₁) ∧ UniformAt U (infiniteEffective G₁) := by
  apply uniform_restrict
  intro f hf hz
  obtain ⟨B,hB⟩ := hf
  have e := defect_bound (system M) (show Bounded f from ⟨B,hB⟩)
  have d : Datum f B (Quotient.defect (system M) f) :=
    ⟨error_nonneg e,hz,hB,fun _ _ _ h k => e ⟨h,k⟩⟩
  obtain ⟨φ,fit,_⟩ := proper_estimate (w := w) d G₁_pos.le (rows d).some rt
  exact dist_le (S:=system M) (l:=fun p => φ p.val) ⟨φ,fun _ => rfl⟩ fit

theorem pair_continuity {w : Model M} {f : Proj M → ℝ} {B ε G : ℝ}
    (h : PairFits w.spectral (readout f) B ε G) (p q : Proj M) :
    |f p - f q| ≤ 2*(B + D G*ε)*‖p.val-q.val‖ + 2*D G*ε := by
  obtain ⟨W,A,_,_,⟨x,hx,ex⟩,⟨y,hy,ey⟩,φ,e,b,_⟩ :=
    h p.val q.val ((w.proj _).mpr p.property) ((w.proj _).mpr q.property)
  have u := e x hx
  have v := e y hy
  dsimp only at u v
  rw [ex,readout_proj] at u
  rw [ey,readout_proj] at v
  have r := (φ.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [Real.norm_eq_abs,map_sub] at r
  change |φ x - φ y| ≤ 2*(B+D G*ε)*‖x.val-y.val‖ at r
  rw [ex,ey] at r
  simp only [abs_le] at u v r ⊢
  constructor <;> linarith

end EMG.Operator
