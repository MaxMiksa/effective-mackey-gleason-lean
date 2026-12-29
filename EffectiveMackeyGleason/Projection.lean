import EffectiveMackeyGleason.Transfer
import EffectiveMackeyGleason.Optimal
import EffectiveMackeyGleason.Closure
import Mathlib.MeasureTheory.Group.Arithmetic

noncomputable section
namespace EMG.Operator
open Constants EMG.Quotient
universe u
variable {M : Type u} [CStarAlgebra M] (w : Model M)

include w in
theorem compact_dual : CompactDual (system M) := by
  intro B
  let z : sa M → ℝ := fun _ => 0
  let eval := fun a : ℝ × (sa M → ℝ) => fun p : Proj M => a.2 p.val
  have c : Continuous eval := continuous_pi fun p => (continuous_apply p.val).comp continuous_snd
  have eq : ballDual (system M) B = eval '' Fields.candidates w.spectral z B := by
    ext k
    constructor
    · rintro ⟨⟨φ,hφ⟩,b⟩
      have hb := (abs_nonneg _).trans (b (zeroProj M))
      have d : Data w.spectral z B 0 :=
        ⟨hb,le_rfl,rfl,fun _ _ => by simpa [z] using hb,fun _ _ _ _ _ => by simp [defect,z]⟩
      refine ⟨(B,⇑φ),Fields.candidate_of_fit d (φ:=φ) ?_ le_rfl,funext fun p => (hφ p).symm⟩
      intro x hx
      let p : Proj M := ⟨x,(w.proj _).mp hx⟩
      simpa only [z,zero_sub,abs_neg,hφ] using b p
    · rintro ⟨⟨r,g⟩,h,rfl⟩
      let L : sa M →ₗ[ℝ] ℝ := { toFun := g, map_add' := h.2.1.1, map_smul' := h.2.1.2 }
      have b (x : sa M) : ‖L x‖ ≤ 4*B*‖x‖ := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (h.1.2 x)
      refine ⟨⟨L.mkContinuous _ b,fun _ => rfl⟩,fun p => ?_⟩
      simpa only [eval,z,zero_sub,abs_neg] using
        (h.2.2 p.val ((w.proj _).mpr p.property)).trans h.1.1.2
  rw [eq]
  exact Fields.compact_candidates.image c

theorem restrict_datum {μ : sa M → ℝ} {B ε : ℝ} (d : Data w.spectral μ B ε) :
    Datum (fun p : Proj M => μ p.val) B ε := by
  refine ⟨d.error_nonneg,d.zero,fun p => d.bound _ ((w.proj _).mpr p.property),?_⟩
  intro p q t h e
  rw [e]
  exact d.add _ _ ((w.proj _).mpr p.property) ((w.proj _).mpr q.property) ((w.orth _ _).mpr h)

theorem qg_uniform {C : ℝ} (hc : 0 ≤ C) :
    QG w.spectral C ↔ UniformAt (system M) C := by
  constructor
  · intro h f hf hz
    obtain ⟨B,hB⟩ := hf
    have a := defect_bound (system M) (show Bounded f from ⟨B,hB⟩)
    have d : Datum f B (Quotient.defect (system M) f) :=
      ⟨error_nonneg a,hz,hB,fun _ _ _ k t => a ⟨k,t⟩⟩
    obtain ⟨φ,fit⟩ := h.2 (datum w d)
    refine dist_le (S:=system M) (l:=fun p => φ p.val) ⟨φ,fun _ => rfl⟩ (fun p => ?_)
    rw [← readout_proj f p]
    exact fit _ ((w.proj _).mpr p.property)
  · intro h
    refine ⟨hc,?_⟩
    intro μ B ε d
    let f := fun p : Proj M => μ p.val
    have a := restrict_datum w d
    have hf : Bounded f := ⟨B,a.bound⟩
    have e : DefectLE (system M) f ε := fun p q t u => a.binary p q t u.1 u.2
    obtain ⟨k,⟨φ,hφ⟩,b⟩ := attain_distance (compact_dual w) hf
    refine ⟨φ,fun x hx => ?_⟩
    let p : Proj M := ⟨x,(w.proj _).mp hx⟩
    have m := (b p).trans ((h _ hf a.zero).trans (mul_le_mul_of_nonneg_left (defect_le e) hc))
    rw [hφ] at m
    exact m

variable {P : Type u} [CompleteLattice P] [HasCompl P] [Corners.Geometry P]
  {w : Model M}

def Reductions (w : Model M) (P : Type u) [CompleteLattice P] [HasCompl P]
    [Corners.Geometry P] : Prop :=
  ∀ {f : Proj M → ℝ} {B ε : ℝ}, Datum f B ε → Nonempty (Reduction w P (readout f) B ε G₁)

theorem lift_of_reductions (no : NoCentralTwo M) (data : Reductions w P) :
    LiftBound w.spectral (bw G₁) := by
  refine ⟨(bw_pos G₁_pos.le).le,?_⟩
  intro μ B ε d
  let f := fun p : Proj M => μ p.val
  obtain ⟨a⟩ := data (restrict_datum w d)
  have fit := pair_fits a.realization a.repr no (datum w (restrict_datum w d))
    a.locality G₁_pos.le a.atlas
  have eq : lift w.spectral μ = lift w.spectral (readout f) := by
    funext x
    apply tsum_congr
    intro n
    have he (y : sa M) : μ (w.spectral.digit y n) = readout f (w.spectral.digit y n) :=
      (readout_proj f ⟨_,(w.proj _).mp (w.spectral.is_digit y n)⟩).symm
    simp only [term,he]
  rw [eq]
  exact (quantitative_lift (datum w (restrict_datum w d)) G₁_pos.le (a.compress fit).some).2.2.2

theorem uniform_iff_linear (no : NoCentralTwo M) (data : Reductions w P) :
    (∃ C, UniformAt (system M) C) ↔ ∃ K, Kzero (sa M) K := by
  rw [← qg_iff_kzero (lift_of_reductions no data)]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨_,(qg_uniform w (le_max_left 0 C)).mpr (uniform_mono h (le_max_right _ _))⟩
  · rintro ⟨C,h⟩
    exact ⟨C,(qg_uniform w h.1).mp h⟩

def AllPairs (w : Model M) : Prop :=
  ∀ {f : Proj M → ℝ} {B ε : ℝ}, Datum f B ε → PairFits w.spectral (readout f) B ε G₁

theorem all_pairs (r : Realization M P) (ρ : Representation M) (no : NoCentralTwo M)
    (loc : ∀ x y z, Generated ρ x y z → ∀ n, Generated ρ x y (w.spectral.digit z n))
    (atlas : ∀ {f : Proj M → ℝ} {B ε : ℝ}, Datum f B ε → ∀ x y, w.spectral.proj x →
      w.spectral.proj y → Nonempty (Diagram w.spectral r ρ (readout f) G₁ x y)) :
    AllPairs w := fun d => pair_fits r ρ no (datum w d) loc G₁_pos.le (atlas d)

def separation (p q : Proj M) := ‖p.val-q.val‖

def quotient_geometry {Q : Type*} {U : System Q} (E : Extension (system M) U)
    (cuts : Cuts E separation) (data : AllPairs w) :
    Geometry E (D G₁) := by
  refine ⟨separation,cuts,?_,?_⟩
  · intro n hn
    obtain ⟨φ,hφ⟩ := E.incl hn
    refine ⟨‖φ‖,norm_nonneg φ,fun p q => ?_⟩
    rw [hφ,hφ,← map_sub,← Real.norm_eq_abs,add_zero]
    exact φ.le_opNorm _
  · intro f hf hz ε he
    obtain ⟨B,hB⟩ := hf
    have d : Datum f B ε :=
      ⟨error_nonneg he,hz,hB,fun _ _ _ k t => he ⟨k,t⟩⟩
    have fit := data d
    have b := (datum w d).bound_nonneg
    have e := d.error
    have t := D_pos G₁_pos.le
    exact ⟨_,show 0 ≤ 2*(B+D G₁*ε) by positivity,pair_continuity (w:=w) fit⟩

theorem quotient_iff {Q : Type*} {U : System Q} (E : Extension (system M) U)
    (cuts : Cuts E separation) (data : AllPairs w)
    {F : ℝ} (finite : FiniteAt E F) :
    (∃ C, UniformAt (system M) C) ↔ ∃ G, UniformAt U G := by
  rw [uniform_iff E (quotient_geometry E cuts data)]
  exact and_iff_right ⟨F,finite⟩

open Filter

theorem norm_closure {f : Proj M → ℝ} {B ε : ℝ} (d : Datum f B ε) (pairs : AllPairs w)
    (S : ℕ → Submodule ℝ (sa M)) (A : ℕ → Set (sa M)) (inc : Monotone A)
    (sub : ∀ n, A n ⊆ (S n : Set (sa M))) (pr : ∀ n, ∀ x ∈ A n, Projection x.val)
    (stage : ∀ n, Closure.SpectralStage (S n) (A n))
    (C : ℕ → ℝ) (hc : ∀ n, 0 ≤ C n) (fin : IsCoboundedUnder (· ≥ ·) atTop C)
    (fit : ∀ n, ∃ g : S n →L[ℝ] ℝ, ∀ x : S n, x.val ∈ A n →
      |readout f x - g x| ≤ C n * ε) :
    ∃ φ : sa M →L[ℝ] ℝ, ‖φ‖ ≤ 2*(B+liminf C atTop*ε) ∧
      ∀ p : Proj M, p.val ∈ closure (⋃ n, A n) →
        |f p - φ p.val| ≤ (liminf C atTop + 2*D G₁)*ε := by
  let Z := {x : sa M | Projection x.val ∧ x ∈ closure (⋃ n, A n)}
  have proj (x : sa M) (hx : x ∈ ⋃ n, A n) : Projection x.val := by
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp hx
    exact pr n _ h
  have b := datum w d
  obtain ⟨φ,hφ,_,ok⟩ := Closure.uhf_norm_closure S A inc sub stage (readout f) Z
    (fun _ h => h.2) b.bound_nonneg d.error (fun p hp => b.bound _ ((w.proj _).mpr (proj p hp)))
    (L:=2*(B+D G₁*ε)) (D:=D G₁) (by
      intro p hp q hq
      simpa only [readout_proj] using
        (show |readout f p - readout f q| ≤ 2*(B+D G₁*ε)*‖p-q‖ + 2*D G₁*ε from by
          rw [show readout f p = f ⟨p,hp.1⟩ from readout_proj f ⟨_,hp.1⟩,
              show readout f q = f ⟨q,proj q hq⟩ from readout_proj f ⟨_,proj q hq⟩]
          exact pair_continuity (w:=w) (pairs d) _ _)) C hc fin fit
  refine ⟨φ,hφ,fun p hp => ?_⟩
  rw [← readout_proj f p]
  exact ok p.val ⟨p.property,hp⟩

theorem centered_borel {μ : sa M → ℝ} (reg : LocalBorel μ)
    (j : NonUnitalStarAlgHom ℂ Plane M) (hj : Function.Injective j)
    (ψ : Ray → ℝ) (hψ : Continuous ψ) (u : ℝ) :
    @Measurable Ray ℝ (borel Ray) _ (fun r => μ (image j r) - ψ r - u) := by
  letI : MeasurableSpace Ray := borel Ray
  letI : BorelSpace Ray := ⟨rfl⟩
  exact ((reg j hj).sub hψ.measurable).sub measurable_const

end EMG.Operator
