import EffectiveMackeyGleason.TableCut
import EffectiveMackeyGleason.SharpAssembly
import EffectiveMackeyGleason.Lifts

noncomputable section
namespace EMG.Sharp
open Sync Case
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

structure Band (S : Spectrum X) where
  V : Submodule ℝ X
  spec : Spectrum V
  retr : X →L[ℝ] V
  image : ∀ p, S.proj p → spec.proj (retr p)
  proj : ∀ p, spec.proj p → S.proj p.val
  orth : ∀ p q, spec.proj p → spec.proj q → spec.orth p q → S.orth p.val q.val

def part (A : Band S) (x : X) := (A.retr x).val

theorem restrict (A : Band S) (d : Data S g B ε) :
    Data A.spec (fun p => g p.val) B ε :=
  ⟨d.bound_nonneg,d.error_nonneg,d.zero,fun p h => d.bound _ (A.proj p h),
    fun p q h k e => d.add _ _ (A.proj p h) (A.proj q k) (A.orth p q h k e)⟩

def Minor (i : Case) (S : Spectrum X) (g : X → ℝ) (ε : ℝ) :=
  ∀ (φ : X →L[ℝ] ℝ) (r : ℝ), Data S (Fields.residual g φ) r ε →
    Schedule (fun p : {p // S.proj p} => p.val) (Fields.residual g φ)
      2 0 r (bill i).pair (odd i 2 (little i)) ε (41*ε)

def Major (i : Case) (S : Spectrum X) (g : X → ℝ) (ε : ℝ) :=
  ∀ (φ : X →L[ℝ] ℝ) (r : ℝ), Data S (Fields.residual g φ) r ε →
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 2*r+164*ε ∧ ∀ ξ : ℝ, 0 < ξ →
      Schedule (fun p : {p // S.proj p} => p.val) (Fields.residual g φ)
        15 w r (bill i).pair (odd i 3 (large i)) ε ((2*pin i+2*41+3)*ε+404*ξ)

structure Bands (i : Case) (S : Spectrum X) (g : X → ℝ) (B ε : ℝ) where
  comm : Band S
  low : Band S
  fin : Band S
  inf : Band S
  cut : ∀ p, S.proj p → Cut S [part comm p,part low p,part fin p,part inf p]
  decompose : ∀ p, S.proj p → part comm p+part low p+part fin p+part inf p = p
  refine : Fields.Refinable comm.spec
  sums : Charges.OrthogonalSums comm.spec
  small : Minor i low.spec (fun p => g p.val) ε
  large : Major i fin.spec (fun p => g p.val) ε
  copies : ProperData i inf.spec (fun p => g p.val) B ε

def Conclusion (S : Spectrum X) (g : X → ℝ) (B ε C F : ℝ) :=
  (∃ φ : X →L[ℝ] ℝ, Fits S g φ (C*ε) ∧ ‖φ‖ ≤ 2*(B+C*ε)) ∧
    MaxBound (lift S g) (F*ε)

theorem theorem_of_bands (i : Case) (graphs : RegularGraph.MSS)
    (data : Data S g B ε) (h : Bands i S g B ε) :
    Conclusion S g B ε (bill i).global (bill i).spectral := by
  obtain ⟨a,ha⟩ := abelian (restrict h.comm data) h.refine h.sums graphs
  have hp : 0 ≤ (bill i).pair := by cases i <;> norm_num [bill]
  obtain ⟨b,hb⟩ := fit_low i (restrict h.low data) (fun φ r d =>
    mesh_of_schedule le_rfl d.bound_nonneg hp data.error_nonneg (h.small φ r d))
  obtain ⟨c,hc⟩ := fit_finite i (restrict h.fin data) (by
    intro φ r d
    obtain ⟨w,hw,cap,k⟩ := h.large φ r d
    exact ⟨w,hw,cap,fun ξ hξ =>
      mesh_of_schedule hw d.bound_nonneg hp data.error_nonneg (k ξ hξ)⟩)
  obtain ⟨d,hd⟩ := infinite i (restrict h.inf data) h.copies
  let φ := a.comp h.comm.retr+b.comp h.low.retr+c.comp h.fin.retr+d.comp h.inf.retr
  have fit : Fits S g φ ((bill i).global*ε) := by
    intro p hp
    have z := (reassemble data (h.cut p hp)).2
    simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,add_zero,List.length_cons,
      List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,← add_assoc,h.decompose p hp] at z
    have ka := abs_le.mp (ha _ (h.comm.image p hp))
    have kb := abs_le.mp (hb _ (h.low.image p hp))
    have kc := abs_le.mp (hc _ (h.fin.image p hp))
    have kd := abs_le.mp (hd _ (h.inf.image p hp))
    unfold part at z
    simp only [φ,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply]
    rw [← (total_price i).1]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp z).1,ka.1,kb.1,kc.1,kd.1],
      by linarith only [(abs_le.mp z).2,ka.2,kb.2,kc.2,kd.2]⟩
  have t := spectral i data φ fit
  exact ⟨⟨φ,fit,t.1⟩,t.2⟩

theorem complex_unrestricted (s : RegularGraph.MSS) (d : Data S g B ε)
    (h : Bands complexFree S g B ε) : Conclusion S g B ε 6763322 54106576 :=
  theorem_of_bands complexFree s d h

theorem complex_borel (s : RegularGraph.MSS) (d : Data S g B ε)
    (h : Bands complexBorel S g B ε) : Conclusion S g B ε 626509 5012072 :=
  theorem_of_bands complexBorel s d h

theorem real_unrestricted (s : RegularGraph.MSS) (d : Data S g B ε)
    (h : Bands realFree S g B ε) : Conclusion S g B ε 9351430 74811440 :=
  theorem_of_bands realFree s d h

theorem real_borel (s : RegularGraph.MSS) (d : Data S g B ε)
    (h : Bands realBorel S g B ε) : Conclusion S g B ε 752253 6018024 :=
  theorem_of_bands realBorel s d h

end EMG.Sharp
