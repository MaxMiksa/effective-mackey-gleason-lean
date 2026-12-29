import EffectiveMackeyGleason.Exceptional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The sharp uniform distance of the spin charge from linear restrictions. -/

noncomputable section
namespace EMG.Jordan.Spin
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem borelCharge (e : H) : @Measurable _ _ (borel (ℝ × H)) _ (charge e) := by
  letI := borel (ℝ × H)
  letI : BorelSpace (ℝ × H) := ⟨rfl⟩
  have h : Continuous fun p : ℝ × H => ⟪p.2,e⟫ := continuous_snd.inner continuous_const
  exact Measurable.ite (isClosed_eq h continuous_const).measurableSet measurable_const
    (Measurable.ite (isClosed_eq h continuous_const).measurableSet measurable_const measurable_const)

theorem sharpLower {e f : H} (he : ⟪e,e⟫ = 1) (hf : ⟪f,f⟫ = 1)
    (ho : ⟪e,f⟫ = 0) (L : (ℝ × H) →ₗ[ℝ] ℝ) {δ : ℝ}
    (h : ∀ p, Proj p → |charge e p - L p| ≤ δ) : 1/2 ≤ δ := by
  by_contra! hd
  have hd' := lowerBound he hf ho L h
  let a : ℝ := δ + 1/2
  let b := Real.sqrt (1-a^2)
  have ha : 0 < a := by unfold a; linarith
  have hu : a < 1 := by unfold a; linarith
  have hb : b^2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  let x := a • e + b • f
  let y := a • e - b • f
  have oh : ⟪f,e⟫ = 0 := by rw [real_inner_comm,ho]
  have hx : ⟪x,x⟫ = 1 := by
    simp [x,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,he,hf,ho,oh]
    nlinarith
  have hy : ⟪y,y⟫ = 1 := by
    simp [y,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,he,hf,ho,oh]
    nlinarith
  have rel : ((1 : ℝ),x) + ((1 : ℝ),y) =
      (1+a) • ((1 : ℝ),e) + (1-a) • ((1 : ℝ),-e) := by
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add,Prod.smul_snd,x,y]
      module
  have eq := congrArg L rel
  simp only [map_add,map_smul,smul_eq_mul] at eq
  have A := (abs_le.mp (h _ (ofUnit he))).2
  have B := (abs_le.mp (h _ (ofUnit (show ⟪-e,-e⟫ = 1 by simp [he])))).2
  have X := (abs_le.mp (h _ (ofUnit hx))).1
  have Y := (abs_le.mp (h _ (ofUnit hy))).1
  have xe : ⟪x,e⟫ = a := by simp [x,inner_add_left,real_inner_smul_left,he,oh]
  have ye : ⟪y,e⟫ = a := by simp [y,inner_sub_left,real_inner_smul_left,he,oh]
  norm_num [charge,spike,he,xe,ye,hu.ne,show a ≠ -1 by linarith] at A B X Y
  have k : 2*a ≤ 4*δ := by
    have h₁ := mul_le_mul_of_nonneg_left A (show 0 ≤ 1+a by linarith)
    have h₂ := mul_le_mul_of_nonneg_left B (show 0 ≤ 1-a by linarith)
    linarith only [h₁,h₂,X,Y,eq]
  unfold a at k
  linarith

def best (e : H) : (ℝ × H) →L[ℝ] ℝ where
  toFun p := ⟪p.2,e⟫ / 2
  map_add' p q := by simp [inner_add_left,add_div]
  map_smul' r p := by simp [real_inner_smul_left]; ring
  cont := (continuous_snd.inner continuous_const).div_const _

theorem sharpUpper {e : H} (he : ⟪e,e⟫ = 1) {p : ℝ × H} (hp : Proj p) :
    |charge e p - best e p| ≤ 1/2 := by
  have ne : ‖e‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg e]
  have np : ‖p.2‖ ≤ 1 := by
    rcases classify hp with rfl | rfl | h
    · simp
    · simp
    · exact h.2.le
  have k := abs_real_inner_le_norm p.2 e
  rw [ne,mul_one] at k
  change |spike ⟪p.2,e⟫ - ⟪p.2,e⟫ / 2| ≤ 1/2
  unfold spike
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [abs_le.mp k]

end EMG.Jordan.Spin
