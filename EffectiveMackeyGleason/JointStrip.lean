import EffectiveMackeyGleason.JointRoof
import Mathlib.Tactic.LinearCombination

/-! On each strip of width one half-step the two ordinates lie in
a rectangle cut into triangles by the sum of the coordinates. -/

noncomputable section
namespace EffectiveMackeyGleason.Joint

def mix (x l r : ℝ) : ℝ := (1-x)*l+x*r

def interp (g : ℕ) (y : ℝ) : ℝ :=
  mix (y-⌊y⌋₊) (value g ⌊y⌋₊) (value g (⌊y⌋₊+1))

theorem mix_mono {x l r L R : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1)
    (hl : l ≤ L) (hr : r ≤ R) : mix x l r ≤ mix x L R :=
  add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hy)) (mul_le_mul_of_nonneg_left hr hx)

theorem mix_zero (l r : ℝ) : mix 0 l r = l := by simp [mix]
theorem mix_one (l r : ℝ) : mix 1 l r = r := by simp [mix]

theorem lower_triangle {x y A B C D l r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y ≤ 1) (h₀ : A+C ≤ l) (h₁ : B+C ≤ r) (h₂ : A+D ≤ r) :
    mix x A B + mix y C D ≤ mix (x+y) l r := by
  unfold mix
  have hc := sub_nonneg.mpr hs
  linear_combination (1-(x+y))*h₀ + x*h₁ + y*h₂

theorem upper_triangle {x y A B C D l r : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (hs : 1 ≤ x+y) (h₀ : B+D ≤ r) (h₁ : B+C ≤ l) (h₂ : A+D ≤ l) :
    mix x A B + mix y C D ≤ mix (x+y-1) l r := by
  have h := lower_triangle (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (by linarith) h₀ h₂ h₁
  unfold mix at *
  linarith

theorem strip_mix (i j k : ℕ) (F G H : ℕ → ℝ)
    (hv : ∀ m n, F m + G n ≤ H (m+n))
    {x y z : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (he : (j:ℝ) + k + (x+y) = i + z) :
    mix x (F j) (F (j+1)) + mix y (G k) (G (k+1)) ≤ mix z (H i) (H (i+1)) := by
  have h₁ : j+k ≤ i+1 := by exact_mod_cast (show (j:ℝ)+k ≤ i+1 by linarith)
  have h₂ : i < j+k+2 := by exact_mod_cast (show (i:ℝ) < j+k+2 by linarith)
  have hk : F (j+1) + G k ≤ H (j+k+1) := by
    simpa only [show j+1+k = j+k+1 by omega] using hv (j+1) k
  rcases lt_trichotomy (j+k) i with e | e | e
  · have eq : j+k+1 = i := by omega
    have er : (j:ℝ)+k+1 = i := by exact_mod_cast eq
    rw [show z = x+y-1 by linarith, ← eq]
    apply upper_triangle hx'.le hy'.le (by linarith) _ hk (hv j (k+1))
    simpa only [show j+1+(k+1) = j+k+1+1 by omega] using hv (j+1) (k+1)
  · have er : (j:ℝ)+k = i := by exact_mod_cast e
    rw [show z = x+y by linarith, ← e]
    exact lower_triangle hx hy (by linarith) (hv j k) hk (hv j (k+1))
  · have eq : j+k = i+1 := by omega
    have er : (j:ℝ)+k = i+1 := by exact_mod_cast eq
    rw [show z = 1 by linarith, show x = 0 by linarith, show y = 0 by linarith,
      mix_one, mix_zero, mix_zero, ← eq]
    exact hv j k

theorem strip_roof (g a i : ℕ) {u y w z : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (he : y+w = i+z) :
    interp g y + interp g w + (w-y)*a*u ≤ mix z (roof g i a u) (roof g (i+1) a u) := by
  let F := fun j : ℕ => (value g j:ℝ) - (j:ℝ)*a*u
  let G := fun k : ℕ => (value g k:ℝ) + (k:ℝ)*a*u
  have hv (m n : ℕ) : F m + G n ≤ roof g (m+n) a u := by
    unfold F G
    linarith [vertex g a m n hu]
  have h := strip_mix i ⌊y⌋₊ ⌊w⌋₊ F G (fun j => roof g j a u) hv
    (sub_nonneg.mpr (Nat.floor_le hy)) (by linarith [Nat.lt_floor_add_one y])
    (sub_nonneg.mpr (Nat.floor_le hw)) (by linarith [Nat.lt_floor_add_one w])
    hz hz' (by linarith)
  apply le_trans _ h
  unfold interp mix F G
  push_cast
  exact le_of_eq (by ring)

end EffectiveMackeyGleason.Joint
