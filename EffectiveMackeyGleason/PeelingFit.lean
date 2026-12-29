import EffectiveMackeyGleason.Peeling

/-! Transfer of a moving two-coordinate fit to a fixed functional.
The direction sets contain the central restrictions, including zero. -/
noncomputable section
namespace EMG.Peeling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : X → Prop} {μ : X → ℝ} {A B C P L ε : ℝ}

def Tests (S : X → Prop) (μ : X → ℝ) (φ : X →L[ℝ] ℝ) (b : ℝ) :=
  ∀ x, S x → |μ x - φ x| ≤ b

def Hull (S : X → Prop) (x : X) := x ∈ closure (convexHull ℝ {y | S y})

theorem transfer {φ ψ : X →L[ℝ] ℝ} {x : X}
    (a : Tests S μ φ A) (b : Tests S μ ψ B) (hx : Hull S x) :
    |φ x - ψ x| ≤ A + B := by
  let T := {y : X | |(φ - ψ) y| ≤ A + B}
  have hc : IsClosed T := isClosed_le (φ - ψ).continuous.abs continuous_const
  have hv : Convex ℝ T := by
    intro u hu v h w t hw ht e
    change |(φ - ψ) u| ≤ A + B at hu
    change |(φ - ψ) v| ≤ A + B at h
    change |(φ - ψ) (w • u + t • v)| ≤ A + B
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg ht]
    refine (add_le_add (mul_le_mul_of_nonneg_left hu hw)
      (mul_le_mul_of_nonneg_left h ht)).trans ?_
    rw [← add_mul,e,one_mul]
  have sub : {y | S y} ⊆ T := by
    intro y hy
    change |φ y - ψ y| ≤ A + B
    have i := abs_le.mp (a y hy)
    have j := abs_le.mp (b y hy)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact closure_minimal (convexHull_min sub hv) hc hx

/-- The half-difference of the two equal-amplitude lines. -/
theorem half_difference {a b u v : ℝ} (ha : |a - u| ≤ C * ε) (hb : |b - v| ≤ C * ε) :
    |(a - b) / 2 - (u - v) / 2| ≤ C * ε := by
  obtain ⟨l,h⟩ := abs_le.mp ha
  obtain ⟨k,t⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Two fixed complex pieces and the remaining real piece. The
comparison functional may depend on the input direction. -/
structure Directions (S : X → Prop) (J : X → ℝ) (C B ε : ℝ) where
  first : X →L[ℝ] X
  second : X →L[ℝ] X
  realPart : X →L[ℝ] X
  one : X → Prop
  two : X → Prop
  realSet : X → Prop
  oneFit : Fits J one (C * ε)
  twoFit : Fits J two (C * ε)
  realFit : Fits J realSet (B * ε)
  parts : ∀ x, S x → realSet (realPart x) ∧
    |J x - J (realPart x) - J (first x + second x)| ≤ ε
  moving : ∀ x, S x → ∃ ψ : X →L[ℝ] ℝ, ∃ U V : X → Prop,
    (∀ y, U y → one y) ∧ (∀ y, V y → two y) ∧
    Tests U J ψ (C * ε) ∧ Tests V J ψ (C * ε) ∧
    Hull U (first x) ∧ Hull V (second x) ∧
    |J (first x + second x) - ψ (first x + second x)| ≤ C * ε

theorem directions (D : Directions S μ C B ε) :
    Fits μ S ((B + 5 * C + 1) * ε) := by
  obtain ⟨a,ha⟩ := D.oneFit
  obtain ⟨b,hb⟩ := D.twoFit
  obtain ⟨c,hc⟩ := D.realFit
  refine ⟨a.comp D.first + b.comp D.second + c.comp D.realPart,fun x hx => ?_⟩
  obtain ⟨r,m⟩ := D.parts x hx
  obtain ⟨ψ,U,V,hu,hv,i,j,p,q,t⟩ := D.moving x hx
  have l := transfer i (ψ := a) (B := C * ε) (fun y hy => ha y (hu y hy)) p
  have k := transfer j (ψ := b) (B := C * ε) (fun y hy => hb y (hv y hy)) q
  rw [map_add] at t
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply]
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp m).1,(abs_le.mp t).1,(abs_le.mp l).1,
      (abs_le.mp k).1,(abs_le.mp (hc _ r)).1]
  · linarith only [(abs_le.mp m).2,(abs_le.mp t).2,(abs_le.mp l).2,
      (abs_le.mp k).2,(abs_le.mp (hc _ r)).2]

/-- A moving column has four sign choices. The discarded part is
the same in each pair differing only at the source. -/
def mixed (a b c d : ℝ) := ((a - b) / 2 - (c - d) / 2) / 2

theorem mixed_error {a b c d v w s t u z : ℝ}
    (l : |a - u - v| ≤ A) (r : |b - u - w| ≤ A)
    (i : |c - z - s| ≤ A) (j : |d - z - t| ≤ A) :
    |mixed a b c d - mixed v w s t| ≤ A := by
  obtain ⟨l₁,h₁⟩ := abs_le.mp l
  obtain ⟨l₂,h₂⟩ := abs_le.mp r
  obtain ⟨l₃,h₃⟩ := abs_le.mp i
  obtain ⟨l₄,h₄⟩ := abs_le.mp j
  unfold mixed
  exact abs_le.mpr ⟨by linarith,by linarith⟩

structure Column (S : X → Prop) (J : X → ℝ) (x : X) (g P ε : ℝ) where
  sectionSet : X → Prop
  subset : ∀ y, sectionSet y → S y
  modulus : Hull sectionSet x
  moving : X →L[ℝ] ℝ
  balanced : Tests sectionSet J moving (18 * ε)
  original : Fin 4 → ℝ
  reduced : Fin 4 → ℝ
  model : Fin 4 → ℝ
  remainder : Bool → ℝ
  value : g = mixed (original 0) (original 1) (original 2) (original 3)
  drop : ∀ i, |original i - remainder (decide (i.val < 2)) - reduced i| ≤ ε
  rank : ∀ i, |reduced i - model i| ≤ P * ε
  extract : mixed (model 0) (model 1) (model 2) (model 3) = moving x

theorem fixed_entry {φ : X →L[ℝ] ℝ} {x : X} {g : ℝ}
    (h : Tests S μ φ (L * ε)) (D : Column S μ x g P ε) :
    |g - φ x| ≤ (1 + P + 18 + L) * ε := by
  have a := mixed_error (u := D.remainder true) (z := D.remainder false)
    (D.drop 0) (D.drop 1) (D.drop 2) (D.drop 3)
  have f (i) : |D.reduced i - 0 - D.model i| ≤ P * ε := by simpa using D.rank i
  have b := mixed_error (f 0) (f 1) (f 2) (f 3)
  have t := transfer D.balanced (ψ := φ) (B := L * ε)
    (fun y hy => h y (D.subset y hy)) D.modulus
  rw [D.extract] at b
  rw [D.value]
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp a).1,(abs_le.mp b).1,(abs_le.mp t).1]
  · linarith only [(abs_le.mp a).2,(abs_le.mp b).2,(abs_le.mp t).2]

theorem fixed_family {I : Type*} {x : I → X} {g : I → ℝ}
    (h : Fits μ S (L * ε)) (cols : ∀ i, Nonempty (Column S μ (x i) (g i) P ε)) :
    ∃ φ : X →L[ℝ] ℝ, ∀ i, |g i - φ (x i)| ≤ (1 + P + 18 + L) * ε := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ,fun i => fixed_entry hφ (cols i).some⟩

/-- Compare the reflected average and a threshold table to the same
linear functional. The linear mesh error vanishes with the mesh. -/
theorem even_price {x y : X} {φ : X →L[ℝ] ℝ} {δ : ℝ}
    (G : Grid S) (a : |μ x - φ x| ≤ (4 + C) * ε)
    (b : |μ y - φ y| ≤ (4 + C) * ε)
    (h : Tests S μ φ ((4 + C) * ε))
    (mesh : ‖G.mean - (1/2 : ℝ) • (x + y)‖ ≤ δ) :
    |(μ x + μ y) / 2 - G.value μ| ≤ 2 * (4 + C) * ε + ‖φ‖ * δ := by
  have t := G.fit h
  have k := (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left mesh (norm_nonneg φ))
  rw [map_sub,map_smul,map_add,smul_eq_mul,Real.norm_eq_abs] at k
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp a).1,(abs_le.mp b).1,(abs_le.mp k).2,(abs_le.mp t).2]
  · linarith only [(abs_le.mp a).2,(abs_le.mp b).2,(abs_le.mp k).1,(abs_le.mp t).1]

end EMG.Peeling
