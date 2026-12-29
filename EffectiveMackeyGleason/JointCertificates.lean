import EffectiveMackeyGleason.JointStage1
import EffectiveMackeyGleason.JointStage2
import EffectiveMackeyGleason.JointStage3
import EffectiveMackeyGleason.JointStage4
import EffectiveMackeyGleason.JointStage5
import EffectiveMackeyGleason.JointStage6
import EffectiveMackeyGleason.JointStage7
import EffectiveMackeyGleason.JointMesh
import Mathlib.Tactic.NormNum

/-! A seven-step chain with exact maxima and one initial interpolation allowance. -/

namespace EffectiveMackeyGleason.Joint

theorem seven_certificates :
    Certified grid0 prices1 envelope1 grid1 220529569 ∧
    Certified grid1 prices2 envelope2 grid2 187079691 ∧
    Certified grid2 prices3 envelope3 grid3 159532544 ∧
    Certified grid3 prices4 envelope4 grid4 136836779 ∧
    Certified grid4 prices5 envelope5 grid5 117827930 ∧
    Certified grid5 prices6 envelope6 grid6 101709640 ∧
    Certified grid6 prices7 envelope7 grid7 87947584 :=
  ⟨stage1, stage2, stage3, stage4, stage5, stage6, stage7⟩

theorem seven_peaks :
    (value grid1 256 = 220529569 ∧ ∀ j ≤ 512, value grid1 j ≤ 220529569) ∧
    (value grid2 256 = 187079691 ∧ ∀ j ≤ 512, value grid2 j ≤ 187079691) ∧
    (value grid3 256 = 159532544 ∧ ∀ j ≤ 512, value grid3 j ≤ 159532544) ∧
    (value grid4 256 = 136836779 ∧ ∀ j ≤ 512, value grid4 j ≤ 136836779) ∧
    (value grid5 256 = 117827930 ∧ ∀ j ≤ 512, value grid5 j ≤ 117827930) ∧
    (value grid6 256 = 101709640 ∧ ∀ j ≤ 512, value grid6 j ≤ 101709640) ∧
    (value grid7 256 = 87947584 ∧ ∀ j ≤ 512, value grid7 j ≤ 87947584) :=
  ⟨stage1.peak, stage2.peak, stage3.peak, stage4.peak, stage5.peak, stage6.peak, stage7.peak⟩

noncomputable def R7 : ℝ := (value grid7 256 : ℝ) / 268435456 + 1 / 512^2

theorem R7_exact : R7 = 1374197/4194304 := by
  rw [R7, stage7.peak.1]
  norm_num

theorem R7_lt : R7 < 328/1000 := by
  rw [R7_exact]
  norm_num

end EffectiveMackeyGleason.Joint
