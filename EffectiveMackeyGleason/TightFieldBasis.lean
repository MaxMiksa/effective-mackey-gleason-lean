import EffectiveMackeyGleason.TightChargeBalanced

noncomputable section
namespace EMG.TightField
open Fields

variable {W Y I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype I]
  {S : Spectrum W} {A : Spectrum Y} {m : W → ℝ} {B e : ℝ}

/-- A diagonal algebra in a moving orthonormal frame. -/
structure Frame (S : Spectrum W) (A : Spectrum Y) where
  push : Y →ₗ[ℝ] W
  proj : ∀ p, A.proj p → S.proj (push p)
  orth : ∀ p q, A.proj p → A.proj q → A.orth p q → S.orth (push p) (push q)

theorem Frame.data (F : Frame S A) (d : Data S m B e) : Data A (m ∘ F.push) B e := by
  refine ⟨d.bound_nonneg,d.error_nonneg,by simp [d.zero],fun p hp => d.bound _ (F.proj p hp),?_⟩
  intro p q hp hq ho
  simpa [defect] using d.add _ _ (F.proj p hp) (F.proj q hq) (F.orth p q hp hq ho)

/-- The diagonal coordinate and one difference coordinate for each
off-diagonal direction. The latter is read in the rotated frame. -/
structure Basis (S : Spectrum W) (A : Spectrum Y) (I : Type*) where
  standard : Frame S A
  rotated : I → Frame S A
  diagonal : W →L[ℝ] Y
  coeff : I → W →L[ℝ] Y
  retract : ∀ y, diagonal (standard.push y) = y
  vanish : ∀ i y, coeff i (standard.push y) = 0

variable (C : Basis S A I)

/-- Two complementary choices on a central piece, possibly interchanged
on a subpiece. Only their difference has to lie on the chosen axis. -/
structure Swap (i : I) (x y : W) : Prop where
  witness : ∃ p q, A.proj p ∧ A.proj q ∧ x = (C.rotated i).push p ∧ y = (C.rotated i).push q ∧
    C.diagonal (x-y) = 0 ∧ C.coeff i (x-y) = p-q ∧ ∀ j, j ≠ i → C.coeff j (x-y) = 0

structure Calibrated (h : W → ℝ) (e : ℝ) : Prop where
  diag : ∀ p, A.proj p → |h (C.standard.push p)| ≤ 29*e
  swap : ∀ i x y, Swap C i x y → |(h x-h y)/2| ≤ 18*e

def assemble (L : Y →L[ℝ] ℝ) (N : I → Y →L[ℝ] ℝ) : W →L[ℝ] ℝ :=
  L.comp C.diagonal + ∑ i, (2:ℝ) • (N i).comp (C.coeff i)

theorem assemble_diag (L : Y →L[ℝ] ℝ) (N : I → Y →L[ℝ] ℝ) (p : Y) :
    assemble C L N (C.standard.push p) = L p := by
  simp [assemble,ContinuousLinearMap.sum_apply,C.retract,C.vanish]

theorem calibrate (hr : Refinable A) (o : Charges.OrthogonalSums A)
    (d : Data S m B e) (L : Y →L[ℝ] ℝ) (diag : Fits A (m ∘ C.standard.push) L (29*e)) :
    ∃ φ : W →L[ℝ] ℝ, (∀ p, φ (C.standard.push p) = L p) ∧ Calibrated C (Fields.residual m φ) e := by
  classical
  choose N hN using fun i => TightCharge.Balanced.fit hr o ((C.rotated i).data d)
  refine ⟨assemble C L N,assemble_diag C L N,?_,?_⟩
  · intro p hp
    rw [Fields.residual,assemble_diag]
    exact diag p hp
  · intro i x y sw
    obtain ⟨p,q,hp,hq,hx,hy,hz,hi,hj⟩ := sw.witness
    have val : assemble C L N (x-y) = 2*N i (p-q) := by
      simp only [assemble,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hz,map_zero,zero_add]
      rw [Finset.sum_eq_single i,hi]
      · intro j _ hne
        rw [hj j hne,map_zero,mul_zero]
      · simp
    rw [map_sub] at val
    have k := hN i p q hp hq
    simp only [Function.comp_apply,← hx,← hy] at k
    unfold Fields.residual
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp k]

theorem calibration (hr : Refinable A) (o : Charges.OrthogonalSums A)
    (d : Data S m B e) :
    ∃ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e := by
  obtain ⟨L,hL⟩ := TightCharge.fit hr o (C.standard.data d)
  obtain ⟨φ,_,k⟩ := calibrate C hr o d L hL
  exact ⟨φ,k⟩

theorem residual_data (d : Data S m B e) (φ : W →L[ℝ] ℝ) :
    Data S (Fields.residual m φ) (B + ‖φ‖) e := by
  apply subtract_data d
  intro p hp
  apply (abs_sub _ _).trans
  apply add_le_add (d.bound p hp)
  rw [← Real.norm_eq_abs]
  exact (φ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (S.unit hp))

theorem positive_bound (D : Spectrum Y) (L : Y →L[ℝ] ℝ) {K : ℝ}
    (h : ∀ p, D.proj p → |L p| ≤ K) (x : Y) (hx : D.positive x) (ux : ‖x‖ ≤ 1) :
    |L x| ≤ K := by
  let V := {r : ℝ | ∃ y, D.positive y ∧ ‖y‖ ≤ 1 ∧ r = |L y|}
  have vb : BddAbove V := by
    refine ⟨‖L‖,?_⟩
    rintro _ ⟨y,_,hy,rfl⟩
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  have step : ∀ r ∈ V, r ≤ (K+sSup V)/2 := by
    rintro _ ⟨z,hz,uz,rfl⟩
    obtain ⟨p,y,hp,hy,uy,rfl⟩ := D.peel z hz uz
    have k : |L y| ≤ sSup V := le_csSup vb ⟨y,hy,uy,rfl⟩
    rw [map_smul,map_add,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [abs_add_le (L p) (L y),h p hp]
  have mem : |L x| ∈ V := ⟨x,hx,ux,rfl⟩
  linarith [le_csSup vb mem,csSup_le (show V.Nonempty from ⟨_,mem⟩) step]

end EMG.TightField
