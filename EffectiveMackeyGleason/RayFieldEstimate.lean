import EffectiveMackeyGleason.Radial

noncomputable section
namespace EMG.RayField
open Constants Radial

variable {f : ℝ → ℝ} {R B : ℝ}

/-- The two triples in this estimate have a common last line. -/
def Common (f : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → |f a + f b - (f (a+b) + f 0)| ≤ R

theorem affine (hr : 0 ≤ R) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |f t| ≤ B)
    (hf : Common f R) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |radialError f t| ≤ R*(1+t) := by
  let v := fun u => |radialError f u| - R*(1+u)
  let S := v '' Set.Icc (0:ℝ) 1
  have bdd : BddAbove S := by
    refine ⟨2*B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hc := abs_add_le ((1-u)*f 0) (u*f 1)
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2),abs_of_nonneg hu.1] at hc
    unfold v radialError
    linarith [abs_sub (f u) ((1-u)*f 0 + u*f 1), hb u hu,
      mul_le_mul_of_nonneg_left (hb 0 (by simp)) (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left (hb 1 (by simp)) hu.1, mul_nonneg hr hu.1]
  have hv (u) (hu : u ∈ Set.Icc (0:ℝ) 1) : v u ≤ sSup S := le_csSup bdd ⟨u,hu,rfl⟩
  have hs : sSup S ≤ sSup S / 2 := by
    apply csSup_le (show S.Nonempty from ⟨_, t, ht, rfl⟩)
    rintro _ ⟨u, ⟨hu,hu'⟩, rfl⟩
    suffices ∃ w ∈ Set.Icc (0:ℝ) 1, 2*v u ≤ v w by
      obtain ⟨w,hw,h⟩ := this
      rw [le_div_iff₀ (by norm_num),mul_comm]
      exact h.trans (hv w hw)
    by_cases h : u+u ≤ 1
    · refine ⟨u+u,⟨by linarith,h⟩,?_⟩
      have k := abs_le.mp (hf u u hu hu h)
      unfold v radialError
      rcases le_total 0 (f u - ((1-u)*f 0 + u*f 1)) with i|i
      · rw [abs_of_nonneg i]
        linarith [le_abs_self (f (u+u)-((1-(u+u))*f 0+(u+u)*f 1))]
      · rw [abs_of_nonpos i]
        linarith [neg_le_abs (f (u+u)-((1-(u+u))*f 0+(u+u)*f 1))]
    · refine ⟨2*u-1,⟨by linarith,by linarith⟩,?_⟩
      have k := hf u (1-u) hu (by linarith) (by linarith)
      have j := hf (1-u) (2*u-1) (by linarith) (by linarith) (by linarith)
      rw [show u+(1-u) = 1 by ring,abs_le] at k
      rw [show 1-u+(2*u-1) = u by ring,abs_le] at j
      unfold v radialError
      rcases le_total 0 (f u - ((1-u)*f 0 + u*f 1)) with i|i
      · rw [abs_of_nonneg i]
        linarith [le_abs_self (f (2*u-1)-((1-(2*u-1))*f 0+(2*u-1)*f 1))]
      · rw [abs_of_nonpos i]
        linarith [neg_le_abs (f (2*u-1)-((1-(2*u-1))*f 0+(2*u-1)*f 1))]
  exact sub_nonpos.mp (show v t ≤ 0 by linarith [hv t ht])

/-- Keep the latitude factor inside the second moment estimate. -/
theorem reproduce_common {y : ℝ} (m : Moments f y) (hr : 0 ≤ R)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |f t| ≤ B) (hf : Common f R) :
    |y - f 1| ≤ (65/16)*R := by
  have side (s : ℝ) (hs : s^2 = 1) : s*(y - f 1) ≤ (65/16)*R := by
    have pos (a : ℝ) : 2*a*s*(y - f 1) ≤ 9*a^2 + (11/6)*R^2 := by
      have test := m (9*a^2+R^2-6*a*s*f 0) (-72*a^2+2*R^2+24*a*s*f 0)
        (144*a^2+R^2) (-2*a*s) (2*a*s*(f 1-f 0)) (by
          intro t ht
          have q : (radialError f t)^2 ≤ (R*(1+t))^2 :=
            sq_le_sq.mpr ((affine hr hb hf ht).trans (le_abs_self _))
          have z := sq_nonneg (a*kernel t - s*radialError f t)
          rw [sub_sq,mul_pow s,hs,one_mul] at z
          unfold kernel at z ⊢
          unfold radialError at z q
          linarith only [z,q])
      linarith only [test]
    rcases hr.eq_or_lt with h|h
    · subst R
      have p := pos (s*(y-f 1)/9)
      nlinarith only [p,sq_nonneg (s*(y-f 1))]
    · apply le_of_mul_le_mul_left _ h
      linarith only [pos (13*R/29),sq_nonneg R]
  exact abs_le.mpr ⟨by linarith [side (-1) (by norm_num)],by linarith [side 1 (by norm_num)]⟩

end EMG.RayField
