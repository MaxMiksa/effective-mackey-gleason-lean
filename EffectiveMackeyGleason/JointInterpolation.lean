import EffectiveMackeyGleason.JointStrip
import EffectiveMackeyGleason.JointCertificates

/-! Linear interpolation on closed cells, reflection and midpoint compression. -/

noncomputable section
namespace EffectiveMackeyGleason.Joint

def potential (g : ℕ) (r : ℝ) := interp g (512*r) / 268435456

theorem closed_cell (g j : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    interp g (j+x) = mix x (value g j) (value g (j+1)) := by
  unfold interp
  rcases hx'.eq_or_lt with e | e
  · subst x
    rw [← Nat.cast_add_one, Nat.floor_natCast, sub_self, mix_zero, mix_one]
  have he : ⌊(j:ℝ)+x⌋₊ = j := (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  rw [he, add_sub_cancel_left]

theorem cell_partition {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ n) :
    ∃ (j : ℕ) (x : ℝ), j < n ∧ 0 ≤ x ∧ x ≤ 1 ∧ y = j+x := by
  rcases hy'.eq_or_lt with e | e
  · refine ⟨n-1, 1, by omega, zero_le_one, le_rfl, ?_⟩
    rw [e, Nat.cast_sub hn, Nat.cast_one]
    ring
  exact ⟨⌊y⌋₊, y-⌊y⌋₊, (Nat.floor_lt hy).mpr e, sub_nonneg.mpr (Nat.floor_le hy),
    by linarith [Nat.lt_floor_add_one y], by ring⟩

theorem initial_real (j : ℕ) (hj : j ≤ 512) :
    (value grid0 j:ℝ) = 4096*j*(512-(j:ℝ)) := by
  rw [initial_grid j hj, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj]
  norm_num

theorem initial_allowance {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    4*r*(1-r) ≤ potential grid0 r + 1/512^2 := by
  obtain ⟨j,x,hj,hx,hx',e⟩ := cell_partition (n := 512) (by decide) (y := 512*r)
    (by linarith) (by norm_num; linarith)
  unfold potential
  rw [e, closed_cell _ _ hx hx', initial_real j (by omega), initial_real (j+1) hj]
  rw [show r = ((j:ℝ)+x)/512 by linarith, Nat.cast_add_one]
  unfold mix
  linarith only [sq_nonneg (2*x-1)]

variable {g d v h p : ℕ}

theorem Certified.reflect (s : Certified g d v h p) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    potential h (1-r) = potential h r := by
  obtain ⟨j,x,hj,hx,hx',e⟩ := cell_partition (n := 512) (by decide) (y := 512*r)
    (by linarith) (by norm_num; linarith)
  have he : 512*(1-r) = (↑(512-(j+1) : ℕ):ℝ)+(1-x) := by
    rw [Nat.cast_sub hj]
    push_cast
    linarith
  unfold potential
  rw [he, e, closed_cell _ _ (sub_nonneg.mpr hx') (by linarith), closed_cell _ _ hx hx',
    show 512-(j+1)+1 = 512-j by omega, s.symmetric (j+1) hj, s.symmetric j (by omega)]
  unfold mix
  ring

theorem Certified.maximum (s : Certified g d v h p) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    potential h r ≤ (p:ℝ)/268435456 := by
  obtain ⟨j,x,hj,hx,hx',e⟩ := cell_partition (n := 512) (by decide) (y := 512*r)
    (by linarith) (by norm_num; linarith)
  unfold potential
  rw [e, closed_cell _ _ hx hx']
  have hl : (value h j:ℝ) ≤ p := by exact_mod_cast s.peak.2 j (by omega)
  have hrj : (value h (j+1):ℝ) ≤ p := by exact_mod_cast s.peak.2 (j+1) hj
  have hm := mix_mono hx hx' hl hrj
  rw [show mix x p p = p by unfold mix; ring] at hm
  linarith

theorem final_allowance {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    potential grid7 r + 1/512^2 ≤ R7 := by
  rw [R7, stage7.peak.1]
  exact add_le_add (stage7.maximum hr hr') le_rfl

theorem Certified.compressed (s : Certified g d v h p) {i : ℕ} (hi : i < 512)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    mix z (value v i) (value v (i+1)) ≤ interp h (((i:ℝ)+z)/2) := by
  let j := i/2
  have hj : j < 256 := by unfold j; omega
  have h₀ : (value v (2*j):ℝ) ≤ value h j := by exact_mod_cast s.even j (by omega)
  have h₁ : (value v (2*j+1):ℝ) ≤ ((value h j:ℝ)+value h (j+1))/2 := by
    have he : 2*(value v (2*j+1):ℝ) ≤ (value h j:ℝ)+value h (j+1) := by
      exact_mod_cast s.chord j hj
    linarith
  have h₂ : (value v (2*j+2):ℝ) ≤ value h (j+1) := by
    rw [show 2*j+2 = 2*(j+1) by omega]
    exact_mod_cast s.even (j+1) hj
  have cases : i = 2*j ∨ i = 2*j+1 := by unfold j; omega
  rcases cases with e | e
  · rw [e, show ((↑(2*j : ℕ):ℝ)+z)/2 = j+z/2 by push_cast; ring,
      closed_cell _ _ (by linarith) (by linarith)]
    apply (mix_mono hz hz' h₀ h₁).trans
    exact le_of_eq (by unfold mix; ring)
  · rw [e, show ((↑(2*j+1 : ℕ):ℝ)+z)/2 = j+(1+z)/2 by push_cast; ring,
      closed_cell _ _ (by linarith) (by linarith)]
    apply (mix_mono hz hz' h₁ h₂).trans
    exact le_of_eq (by unfold mix; ring)

end EffectiveMackeyGleason.Joint
