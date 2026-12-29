import EffectiveMackeyGleason.JointReflection

/-! A right-endpoint estimate uniform in the grid and the spectral tail. -/

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.Joint

variable {r : ℝ} {R L : ℝ → ℝ}

theorem sample_le (g : ℕ) (p : Mirror.Tails r R L) {m : ℕ} (hm : 0 < m) :
    sample g m R ≤ average g R + 1024/(m:ℝ) := by
  let t := fun i : ℕ => (i:ℝ)/m
  let c := fun i => 1024*(1-R (t i))
  let f := fun x => potential g (R x)
  have mh : (0:ℝ) < m := by positivity
  have tz : t 0 = 0 := by simp [t]
  have tm : t m = 1 := div_self mh.ne'
  have mt : Monotone t := fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) mh.le
  have hi : ∀ i < m, IntervalIntegrable f volume (t i) (t (i+1)) := by
    intro i him
    apply (tail_integrable g p).mono_set
    rw [Set.uIcc_of_le (mt (Nat.le_succ i)), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (tz.ge.trans (mt (Nat.zero_le i))) ((mt him).trans tm.le)
  have he : ∀ i < m, f (t (i+1))/m ≤
      (∫ x in t i..t (i+1), f x) + (c (i+1)-c i)/m := by
    intro i him
    have hlo : 0 ≤ t i := tz.ge.trans (mt (Nat.zero_le i))
    have hhi : t (i+1) ≤ 1 := (mt him).trans tm.le
    have hab := mt (Nat.le_succ i)
    let C := f (t (i+1)) - (c (i+1)-c i)
    have hle : (∫ _ in t i..t (i+1), C) ≤ ∫ x in t i..t (i+1), f x := by
      apply integral_mono_on hab intervalIntegrable_const (hi i him)
      intro x hx
      have ha : t i ∈ Icc (0:ℝ) 1 := ⟨hlo,hab.trans hhi⟩
      have hb : t (i+1) ∈ Icc (0:ℝ) 1 := ⟨hlo.trans hab,hhi⟩
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hlo.trans hx.1,hx.2.trans hhi⟩
      have q := potential_gap g (p.range _ hb).1 (p.range _ hx').1
      rw [abs_of_nonpos (sub_nonpos.mpr (p.decreasing hx' hb hx.2))] at q
      unfold C c f
      linarith only [(abs_le.mp q).2,p.decreasing ha hx' hx.1]
    rw [intervalIntegral.integral_const,smul_eq_mul,
      show t (i+1)-t i = 1/m by unfold t; push_cast; ring] at hle
    unfold C at hle
    rw [← sub_le_iff_le_add,← sub_div,div_eq_mul_one_div,mul_comm]
    exact hle
  have hsum := sum_le_sum (s := Finset.range m) (fun i hi' => he i (mem_range.mp hi'))
  rw [← sum_div,sum_add_distrib,sum_integral_adjacent_intervals hi,← sum_div,
    sum_range_sub c,tz,tm] at hsum
  have hc : c m - c 0 ≤ 1024 := by
    unfold c
    rw [tz,tm]
    linarith [(p.range 1 ⟨zero_le_one,le_rfl⟩).1,(p.range 0 ⟨le_rfl,zero_le_one⟩).2]
  unfold sample average
  simp only [f,t,Nat.cast_add,Nat.cast_one] at hsum
  exact hsum.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hc mh.le))

theorem sampled_contraction (n : ℕ) (hn : n < 7) (hr : r ∈ Icc (0:ℝ) 1)
    {m : ℕ} (hm : 0 < m)
    {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (A B : J → ℝ → ℝ) (tails : ∀ j, Mirror.Tails r (A j) (B j))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hmom : (20/41)*r*(1-r) - δ ≤ ∑ j, w j * Mirror.moment r (A j)) :
    ∑ j, w j * sample (grid n) m (A j) ≤
      potential (grid (n+1)) r + (8*δ + 1024/(m:ℝ)) := by
  obtain ⟨h₀,h₁,_,hv⟩ := Mirror.side_facts hr
  have hs' : potential (grid (n+1)) (Mirror.side r) = potential (grid (n+1)) r := by
    unfold Mirror.side
    rcases le_total r (1-r) with e | e
    · rw [min_eq_left e]
    · rw [min_eq_right e,grid_reflect (n+1) hn hr.1 hr.2]
  rw [← hs']
  apply grid_mean_le n hn w _ (fun j => Mirror.moment r (A j)) h₀ h₁ hw hs hδ
  · rw [mul_assoc (20/41:ℝ), hv, ← mul_assoc]
    exact hmom
  · intro T hT _ j
    linarith only [sample_le (grid n) (tails j) hm,tail_compare n hn.le (tails j) hr hT]

end EffectiveMackeyGleason.Joint
