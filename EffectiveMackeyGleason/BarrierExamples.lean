import EffectiveMackeyGleason.BarrierLines

open Filter Topology Set Matrix
noncomputable section
namespace EffectiveMackeyGleason.Barrier
open Mirror (h potential sample)

variable {I : Type*} [Fintype I] [DecidableEq I] {i j : I}
  {S P : Matrix I I ℂ}

/-- The bound is uniform over the tail law, so the reflection may be
chosen after both the table and the mesh have been specified. -/
theorem uniform_sample {r c : ℝ} (hr : r ∈ Ioc (0:ℝ) (1/2))
    (hc : c < ratio r) {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, ∀ R, Law r R → c*h r + err m < sample m R := by
  have hlim : Tendsto (fun m : ℕ => h (2*r)/(2*r)/(m:ℝ) + err m) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun m : ℕ => h (2*r)/(2*r)/(m:ℝ)) atTop (𝓝 0)).add he
  filter_upwards [eventually_gt_atTop 0, hlim.eventually
    (gt_mem_nhds (sub_pos.mpr (mul_lt_mul_of_pos_right hc (h_pos hr))))] with m hm hε
  change h (2*r)/(2*r)/m + err m < ratio r*h r - c*h r at hε
  intro R p
  linarith only [hε,sampled_lower p hr hm]

def cost (F : (ℝ → ℝ) → ℝ) (hp : Line P) (hs : S.IsHermitian) :=
  F (reflected hp.hermitian hp.idem hs)

def fourCost (F : (ℝ → ℝ) → ℝ) (hij : i ≠ j) (hs : S.IsHermitian) :=
  |(1/4:ℝ)| * cost F (axis_line i) hs + |(1/4:ℝ)| * cost F (axis_line j) hs +
  |(-1/4:ℝ)| * cost F (plus_line hij) hs + |(-1/4:ℝ)| * cost F (minus_line hij) hs

theorem weights :
    (1/4:ℝ)+1/4+(-1/4)+(-1/4) = 0 ∧
    |(1/4:ℝ)| + |(1/4:ℝ)| + |(-1/4:ℝ)| + |(-1/4:ℝ)| = 1 ∧
    (1/2:ℝ)+(-1/2) = 0 ∧ |(1/2:ℝ)| + |(-1/2:ℝ)| = 1 := by
  norm_num [abs_div]

theorem four_transfer {F : (ℝ → ℝ) → ℝ} {b : ℝ} (hij : i ≠ j)
    (hs : S.IsHermitian) (hu : S*S=1)
    (low : ∀ R, Law (1/(Fintype.card I:ℝ)) R → b < F R) :
    b < fourCost F hij hs := by
  have aux : ∀ {Q : Matrix I I ℂ} (hq : Line Q), b < cost F hq hs :=
    fun hq => low _ (hq.law hs hu)
  unfold fourCost
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4),abs_of_neg (by norm_num : (-1/4:ℝ) < 0)]
  linarith only [aux (axis_line i),aux (axis_line j),aux (plus_line hij),aux (minus_line hij)]

theorem repeated_obstruction (i : I) (hn : Fintype.card I = 256)
    (hs : S.IsHermitian) (hu : S*S=1) :
    3/4*h (1/256) <
      |(1/2:ℝ)| * cost potential (axis_line i) hs +
      |(-1/2:ℝ)| * cost potential (axis_line i) hs := by
  have e := (axis_line i).law hs hu
  rw [hn,Nat.cast_ofNat] at e
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_of_neg (by norm_num : (-1/2:ℝ) < 0)]
  unfold cost
  linarith only [strict_lower e]

theorem distinct_obstruction (hij : i ≠ j) (hn : Fintype.card I = 256)
    (hs : S.IsHermitian) (hu : S*S=1) :
    3/4*h (1/256) < fourCost potential hij hs := by
  apply four_transfer hij hs hu
  rw [hn,Nat.cast_ofNat]
  exact fun _ p => strict_lower p

theorem adaptive_obstruction (hij : i ≠ j) (hn : Fintype.card I = 256)
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, ∀ S : Matrix I I ℂ, ∀ hs : S.IsHermitian, S*S=1 →
      3/4*h (1/256) + err m < fourCost (sample m) hij hs := by
  filter_upwards [uniform_sample (by norm_num) strict_ratio he] with m hm
  intro S hs hu
  apply four_transfer hij hs hu
  rw [hn,Nat.cast_ofNat]
  exact hm

theorem dimension_obstruction {c : ℝ} (hc : c < (2:ℝ)^(-1/3:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : Fin n, ∀ hij : i ≠ j,
      ∀ S : Matrix (Fin n) (Fin n) ℂ, ∀ hs : S.IsHermitian, S*S=1 →
      c*h (1/(n:ℝ)) < fourCost potential hij hs := by
  filter_upwards [eventually_ge_atTop 2, ratio_limit.eventually (lt_mem_nhds hc)] with n hn hcn
  intro i j hij S hs hu
  apply four_transfer hij hs hu
  rw [Fintype.card_fin]
  intro R p
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hr : 1/(n:ℝ) ∈ Ioc (0:ℝ) (1/2) :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hn'⟩
  exact (mul_lt_mul_of_pos_right hcn (h_pos hr)).trans_le (continuous_lower p hr)

def variance (R : ℝ → ℝ) := ∫ t in (0:ℝ)..1, R t*(1-R t)

theorem quadratic_obstruction {c : ℝ} (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : Fin n, ∀ hij : i ≠ j,
      ∀ S : Matrix (Fin n) (Fin n) ℂ, ∀ hs : S.IsHermitian, S*S=1 →
      c*(1/(n:ℝ)*(1-1/(n:ℝ))) < fourCost variance hij hs := by
  filter_upwards [eventually_ge_atTop 2, quadratic_limit.eventually (lt_mem_nhds hc)]
    with n hn hcn
  intro i j hij S hs hu
  apply four_transfer hij hs hu
  rw [Fintype.card_fin]
  intro R p
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hr : 1/(n:ℝ) ∈ Ioc (0:ℝ) (1/2) :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hn'⟩
  exact (mul_lt_mul_of_pos_right hcn (mul_pos hr.1 (by linarith [hr.2] :
    0 < 1-1/(n:ℝ)))).trans_le (quadratic_lower p hr)

end EffectiveMackeyGleason.Barrier
