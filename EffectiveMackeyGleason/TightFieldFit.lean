import EffectiveMackeyGleason.TightFieldSteps

noncomputable section
namespace EMG.TightField

variable {W Y Z I T U V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Spectrum W} {A : Spectrum Y} {D : Spectrum Z} {m : W → ℝ} {B e : ℝ}
  {C : Basis S A I} {i : Branch} {P : T → W} {R : U → W × W} {corner : W → Prop}

/-- Both estimates refer to the very same continuous linear functional. -/
def FieldFit (S : Spectrum W) (corner : W → Prop) (m : W → ℝ)
    (φ : W →L[ℝ] ℝ) (pair full e : ℝ) : Prop :=
  (∀ p, corner p → |m p - φ p| ≤ pair*e) ∧ Fits S m φ (full*e)

theorem real_fit [Fintype I] (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (proj : ∀ x, S.proj (P x))
    (pair : ∀ p, corner p → PairSplit C R p)
    (full : ∀ p, S.proj p → RankSplit C P p)
    (F J : Symmetry S V)
    (tests : ∀ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e →
      Reflected S R i (Fields.residual m φ) e F J ∧ RankSteps C P i (Fields.residual m φ) e) :
    ∃ φ, FieldFit S corner m φ i.realPair i.realFull e := by
  obtain ⟨φ,k⟩ := calibration C hr o d
  obtain ⟨t,u⟩ := tests φ k
  have dh := residual_data d φ
  refine ⟨φ,fun p hp => (pair p hp).bound dh k (reflected_bound dh t),?_⟩
  intro p hp
  rw [← i.real_account]
  exact (full p hp).bound dh k (rank_bound dh k proj u)

/-- A phase-rotated real chart for one complex line. Each positive coefficient
multiplies the half-difference of two equal-amplitude projections. -/
structure Phase (C : Basis S A I) (D : Spectrum Z) (corner : W → Prop)
    (x : W) (V : Type*) where
  chart : Basis S A (Fin 3)
  same : chart.standard = C.standard
  rays : V → W
  proj : ∀ v, S.proj (rays v)
  hit : ∃ v, rays v = x
  direction : Fin 3 → Z →L[ℝ] W
  slices : ∀ j z, D.proj z → ∃ p q, corner p ∧ corner q ∧
    Swap chart j p q ∧ direction j z = (1/2:ℝ) • (p-q)
  coefficient : Fin 3 → Z
  positive : ∀ j, D.positive (coefficient j)
  unit : ∀ j, ‖coefficient j‖ ≤ 1
  expand : ∃ a, x = C.standard.push a + ∑ j, direction j (coefficient j)

theorem Phase.compare {x : W} (M : Phase C D corner x V) (φ ψ : W →L[ℝ] ℝ)
    (eq : ∀ a, ψ (C.standard.push a) = φ (C.standard.push a))
    (k : Calibrated M.chart (Fields.residual m ψ) e)
    (pair : ∀ p, corner p → |m p - φ p| ≤ i.complexPair*e) :
    |ψ x - φ x| ≤ 3*(18+i.complexPair)*e := by
  let L := ψ - φ
  have term (j) : |L (M.direction j (M.coefficient j))| ≤ (18+i.complexPair)*e := by
    apply positive_bound D (L.comp (M.direction j)) _ _ (M.positive j) (M.unit j)
    intro z hz
    obtain ⟨p,q,hp,hq,sw,val⟩ := M.slices j z hz
    have u := k.swap j _ _ sw
    unfold Fields.residual at u
    rw [ContinuousLinearMap.comp_apply,val,map_smul,smul_eq_mul,map_sub]
    simp only [L,ContinuousLinearMap.sub_apply]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp u,abs_le.mp (pair p hp),abs_le.mp (pair q hq)]
  have v := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := Finset.univ) (fun j _ => term j))
  obtain ⟨a,hx⟩ := M.expand
  change |L x| ≤ _
  have z : L (C.standard.push a) = 0 := sub_eq_zero.mpr (eq a)
  rw [hx,map_add,z,zero_add,map_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  norm_num at v
  linarith

theorem Phase.bound {x : W} (M : Phase C D corner x V)
    (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (φ : W →L[ℝ] ℝ) (L : Y →L[ℝ] ℝ)
    (diag : Fits A (m ∘ C.standard.push) L (29*e))
    (val : ∀ a, φ (C.standard.push a) = L a)
    (pair : ∀ p, corner p → |m p - φ p| ≤ i.complexPair*e)
    (steps : ∀ ψ : W →L[ℝ] ℝ, Calibrated M.chart (Fields.residual m ψ) e →
      RankSteps M.chart M.rays i (Fields.residual m ψ) e) :
    |m x - φ x| ≤ i.complexLine*e := by
  obtain ⟨ψ,u,k⟩ := calibrate M.chart hr o d L (by rw [M.same]; exact diag)
  have eq (a) : ψ (C.standard.push a) = φ (C.standard.push a) := by
    rw [val,← M.same,u]
  have diff := M.compare φ ψ eq k pair
  obtain ⟨v,hv⟩ := M.hit
  have b := rank_bound (residual_data d ψ) k M.proj (steps ψ k) v
  rw [hv,Fields.residual] at b
  unfold Branch.complexLine
  linarith [abs_sub_le (m x) (ψ x) (φ x)]

theorem complex_fit [Fintype I] (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (proj : ∀ x, S.proj (R x).1 ∧ S.proj (R x).2)
    (pair : ∀ p, corner p → PairSplit C R p)
    (full : ∀ p, S.proj p → RankSplit C P p)
    (test : ∀ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e →
      BlochSteps C R i (Fields.residual m φ) e)
    (M : ∀ x, Phase C D corner (P x) V)
    (steps : ∀ x (ψ : W →L[ℝ] ℝ), Calibrated (M x).chart (Fields.residual m ψ) e →
      RankSteps (M x).chart (M x).rays i (Fields.residual m ψ) e) :
    ∃ φ, FieldFit S corner m φ i.complexPair i.complexFull e := by
  obtain ⟨L,hL⟩ := TightCharge.fit hr o (C.standard.data d)
  obtain ⟨φ,val,k⟩ := calibrate C hr o d L hL
  have dh := residual_data d φ
  have bound (p) (hp : corner p) : |m p - φ p| ≤ i.complexPair*e :=
    (pair p hp).bound dh k (bloch_bound dh k proj (test φ k))
  refine ⟨φ,bound,?_⟩
  intro p hp
  rw [← i.complex_account]
  exact (full p hp).bound dh k (fun x => (M x).bound hr o d φ L hL val bound (steps x))

end EMG.TightField
