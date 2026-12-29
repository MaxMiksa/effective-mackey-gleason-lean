import EffectiveMackeyGleason.TerminalMixScalar
import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.TerminalMix

def grid (m : ℕ) (F R : ℝ → ℝ) : ℝ :=
  (∑ i ∈ range m, F (R (((i:ℝ)+1)/m)))/(m:ℝ)

/-- A monotone correction pays for the upward variation of the sampled function. -/
theorem right_grid {R F G : ℝ → ℝ} {B : ℝ} {m : ℕ} (hm : 0 < m)
    (hR : ∀ t ∈ Icc (0:ℝ) 1, R t ∈ Icc (0:ℝ) 1)
    (dec : AntitoneOn R (Icc (0:ℝ) 1))
    (hf : IntervalIntegrable (fun x => F (R x)) volume 0 1)
    (diff : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      G b ≤ G a ∧ F a - F b ≤ G a - G b)
    (width : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, G x - G z ≤ B) :
    grid m F R ≤ (∫ x in (0:ℝ)..1, F (R x)) + B/m := by
  let t := fun i : ℕ => (i:ℝ)/m
  let g := fun i => G (R (t i))
  let f := fun x => F (R x)
  have mh : (0:ℝ) < m := by positivity
  have tz : t 0 = 0 := by simp [t]
  have tm : t m = 1 := div_self mh.ne'
  have mt : Monotone t := fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) mh.le
  have hi : ∀ i < m, IntervalIntegrable f volume (t i) (t (i+1)) := by
    intro i him
    apply hf.mono_set
    rw [Set.uIcc_of_le (mt (Nat.le_succ i)), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (tz.ge.trans (mt (Nat.zero_le i))) ((mt him).trans tm.le)
  have he : ∀ i < m, f (t (i+1))/m ≤
      (∫ x in t i..t (i+1), f x) + (g (i+1)-g i)/m := by
    intro i him
    have hlo : 0 ≤ t i := tz.ge.trans (mt (Nat.zero_le i))
    have hhi : t (i+1) ≤ 1 := (mt him).trans tm.le
    have hab := mt (Nat.le_succ i)
    let C := f (t (i+1)) - (g (i+1)-g i)
    have hle : (∫ _ in t i..t (i+1), C) ≤ ∫ x in t i..t (i+1), f x := by
      apply integral_mono_on hab intervalIntegrable_const (hi i him)
      intro x hx
      have ha : t i ∈ Icc (0:ℝ) 1 := ⟨hlo,hab.trans hhi⟩
      have hb : t (i+1) ∈ Icc (0:ℝ) 1 := ⟨hlo.trans hab,hhi⟩
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hlo.trans hx.1,hx.2.trans hhi⟩
      have q := (diff (hR _ hb).1 (dec hx' hb hx.2) (hR _ hx').2).2
      have s := (diff (hR _ hx').1 (dec ha hx' hx.1) (hR _ ha).2).1
      unfold C g f
      linarith
    rw [intervalIntegral.integral_const,smul_eq_mul,
      show t (i+1)-t i = 1/m by unfold t; push_cast; ring] at hle
    unfold C at hle
    rw [← sub_le_iff_le_add,← sub_div,div_eq_mul_one_div,mul_comm]
    exact hle
  have hsum := sum_le_sum (s := Finset.range m) (fun i hi' => he i (mem_range.mp hi'))
  rw [← sum_div,sum_add_distrib,sum_integral_adjacent_intervals hi,← sum_div,
    sum_range_sub g,tz,tm] at hsum
  have hw : g m - g 0 ≤ B := width _ (hR _ (by rw [tm]; simp)) _ (hR _ (by rw [tz]; simp))
  unfold grid
  simp only [f,t,Nat.cast_add,Nat.cast_one] at hsum
  exact hsum.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hw mh.le))

def profile (a x : ℝ) := step a (y x) / 2

theorem profile_mem {a x : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2))
    (hx : x ∈ Icc (0:ℝ) 1) : profile a x ∈ Icc (0:ℝ) (1/2) :=
  ⟨div_nonneg (step_mem ha (y_mem hx)).1 (by norm_num),
    div_le_div_of_nonneg_right (step_mem ha (y_mem hx)).2 (by norm_num)⟩

theorem profile_mono {a x z : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2))
    (hx : 0 ≤ x) (hxz : x ≤ z) (hz : z ≤ 1/2) : profile a x ≤ profile a z := by
  have hy : y x ≤ y z := by
    unfold y
    nlinarith [mul_nonneg (sub_nonneg.mpr hxz) (show 0 ≤ 1-z-x by linarith)]
  have hs := (step_slope ha (y_mem ⟨hx,by linarith⟩)
    (y_mem ⟨hx.trans hxz,by linarith⟩) hy).1
  unfold profile
  linarith

theorem profile_symm (a x : ℝ) : profile a (1-x) = profile a x := by
  unfold profile y
  rw [show 4*(1-x)*(1-(1-x)) = 4*x*(1-x) by ring]

theorem profile_grid {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2))
    {R : ℝ → ℝ} {m : ℕ} (hm : 0 < m)
    (hR : ∀ t ∈ Icc (0:ℝ) 1, R t ∈ Icc (0:ℝ) 1)
    (dec : AntitoneOn R (Icc (0:ℝ) 1))
    (hf : IntervalIntegrable (fun x => profile a (R x)) volume 0 1) :
    grid m (profile a) R ≤ (∫ x in (0:ℝ)..1, profile a (R x)) + (1/2)/m := by
  apply right_grid (G := fun x => profile a (min (1-x) (1/2))) hm hR dec hf
  · intro x z hx hxz hz
    constructor
    · exact profile_mono ha (le_min (by linarith) (by norm_num))
        (min_le_min_right _ (by linarith)) (min_le_right _ _)
    rcases le_total (1-x) (1/2) with l | l
    · rw [min_eq_left l, min_eq_left (show 1-z ≤ 1/2 by linarith), profile_symm,profile_symm]
    rw [min_eq_right l]
    rcases le_total (1-z) (1/2) with q | q
    · rw [min_eq_left q,profile_symm]
      linarith [profile_mono ha hx (show x ≤ 1/2 by linarith) le_rfl]
    rw [min_eq_right q]
    linarith [profile_mono ha hx hxz (by linarith)]
  · intro x hx z hz
    have aux : ∀ u ∈ Icc (0:ℝ) 1, min (1-u) (1/2) ∈ Icc (0:ℝ) 1 := fun u hu =>
      ⟨le_min (sub_nonneg.mpr hu.2) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
    exact sub_le_self _ (profile_mem ha (aux z hz)).1 |>.trans (profile_mem ha (aux x hx)).2

end EffectiveMackeyGleason.TerminalMix
