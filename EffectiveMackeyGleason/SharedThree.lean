import EffectiveMackeyGleason.SharedField

/-! A single correction for each position, shared by ranks one and two. -/
noncomputable section
namespace EMG.SharedThree
open SharedCosts TightField SharedField

variable {W Y Z I T : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Spectrum W} {A : Spectrum Y} {D : Spectrum Z} {C : TightField.Basis S A I}
  {m : W → ℝ} {B e K : ℝ}

/-- Peel both positive contractions at once. Testing signed differences,
rather than bounding the two terms separately, avoids doubling the cost. -/
theorem signed_bound (D : Spectrum Z) (L : Z →L[ℝ] ℝ)
    (test : ∀ p q, D.proj p → D.proj q → |L (p-q)| ≤ K)
    (x y : Z) (hx : D.positive x) (hy : D.positive y) (ux : ‖x‖ ≤ 1) (uy : ‖y‖ ≤ 1) :
    |L (x-y)| ≤ K := by
  let V := {r : ℝ | ∃ a b, D.positive a ∧ D.positive b ∧ ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ r = |L (a-b)|}
  have vb : BddAbove V := by
    refine ⟨‖L‖*2,?_⟩
    rintro _ ⟨a,b,_,_,ua,ub,rfl⟩
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le a b).trans (by linarith)) (norm_nonneg _))
  have step : ∀ r ∈ V, r ≤ (K+sSup V)/2 := by
    rintro _ ⟨a,b,ha,hb,ua,ub,rfl⟩
    obtain ⟨p,u,hp,hu,du,rfl⟩ := D.peel a ha ua
    obtain ⟨q,v,hq,hv,dv,rfl⟩ := D.peel b hb ub
    have k : |L (u-v)| ≤ sSup V := le_csSup vb ⟨u,v,hu,hv,du,dv,rfl⟩
    rw [← smul_sub,show p+u-(q+v) = (p-q)+(u-v) by abel,map_smul,map_add,smul_eq_mul,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [abs_add_le (L (p-q)) (L (u-v)),test _ _ hp hq]
  have mem : |L (x-y)| ∈ V := ⟨x,y,hx,hy,ux,uy,rfl⟩
  linarith [le_csSup vb mem,csSup_le (show V.Nonempty from ⟨_,mem⟩) step]

/-- A real chart adapted to the projection, with the original diagonal. -/
structure Chart (C : TightField.Basis S A I) (D : Spectrum Z) (good : W → W → Prop)
    (x : W) (T : Type*) where
  basis : TightField.Basis S A (Fin 3)
  same : basis.standard = C.standard
  lines : T → W
  proj : ∀ t, S.proj (lines t)
  split : RankSplit basis lines x
  direction : Fin 3 → Z →L[ℝ] W
  slices : ∀ j p q, D.proj p → D.proj q → ∃ u v, good u v ∧ Swap basis j u v ∧
    direction j (p-q) = (1/2:ℝ) • (u-v)
  coefficient : Fin 3 → Z
  unit : ∀ j, ‖coefficient j‖ ≤ 1
  expand : ∃ a, x = C.standard.push a + ∑ j, direction j (coefficient j)

variable {good : W → W → Prop} {x : W}

theorem Chart.compare (M : Chart C D good x T) (φ ψ : W →L[ℝ] ℝ)
    (eq : ∀ a, ψ (C.standard.push a) = φ (C.standard.push a))
    (k : Calibrated M.basis (Fields.residual m ψ) e)
    (fixed : ∀ u v, good u v → |TightField.Odd (Fields.residual m φ) (u,v)| ≤ K*e) :
    |ψ x - φ x| ≤ 3*(18+K)*e := by
  let L := ψ - φ
  have term (j) : |L (M.direction j (M.coefficient j))| ≤ (18+K)*e := by
    obtain ⟨a,b,ha,hb,ua,ub,h⟩ := D.split _ (M.unit j)
    rw [h]
    apply signed_bound D (L.comp (M.direction j)) _ _ _ ha hb ua ub
    intro p q hp hq
    obtain ⟨u,v,i,s,t⟩ := M.slices j p q hp hq
    have f := fixed u v i
    have z := k.swap j _ _ s
    simp only [TightField.Odd,Fields.residual] at f z
    rw [ContinuousLinearMap.comp_apply,t,map_smul,smul_eq_mul,map_sub]
    simp only [L,ContinuousLinearMap.sub_apply]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp f,abs_le.mp z]
  have v := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := Finset.univ) (fun j _ => term j))
  obtain ⟨a,hx⟩ := M.expand
  change |L x| ≤ _
  have z : L (C.standard.push a) = 0 := sub_eq_zero.mpr (eq a)
  rw [hx,map_add,z,zero_add,map_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  norm_num at v
  linarith

theorem fit [Fintype I] (b : Bool) (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (fixed : ∀ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e →
      ∀ u v, good u v → |TightField.Odd (Fields.residual m φ) (u,v)| ≤ K*e)
    (M : ∀ x, S.proj x → Chart C D good x T)
    (steps : ∀ x hx (ψ : W →L[ℝ] ℝ), Calibrated (M x hx).basis (Fields.residual m ψ) e →
      RankTest (M x hx).basis (M x hx).lines b (Fields.residual m ψ) e) :
    ∃ φ : W →L[ℝ] ℝ, Fits S m φ ((symmetricThree b + 3*(18+K))*e) := by
  obtain ⟨L,hL⟩ := TightCharge.fit hr o (C.standard.data d)
  obtain ⟨φ,val,k⟩ := calibrate C hr o d L hL
  refine ⟨φ,?_⟩
  intro p hp
  let N := M p hp
  obtain ⟨ψ,u,j⟩ := calibrate N.basis hr o d L (by rw [N.same]; exact hL)
  have eq (a) : ψ (C.standard.push a) = φ (C.standard.push a) := by
    rw [val,← N.same,u]
  have diff := N.compare φ ψ eq j (fixed φ k)
  have bound := symmetric_bound (residual_data d ψ) j N.proj (steps p hp ψ j) N.split
  unfold Fields.residual at bound
  linarith [abs_sub_le (m p) (ψ p) (φ p)]

end EMG.SharedThree
