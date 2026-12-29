import EffectiveMackeyGleason.CornerPriceDistance
import EffectiveMackeyGleason.Peeling

/-! Distance comparison for corners, from projection gluing, reflection
and threshold data. All linear maps act on the ambient real space. -/
noncomputable section
namespace EMG.CornerPrice

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S T U : X → Prop} {μ : X → ℝ} {p q u ε E A : ℝ}

/-- A spread of a fixed functional, without minimization. -/
structure Width (S : X → Prop) (μ : X → ℝ) (φ : X →L[ℝ] ℝ) (v : ℝ) : Prop where
  bound : ∀ x, S x → ∀ y, S y → μ x - φ x - (μ y - φ y) ≤ v
  least : ∀ t, (∀ x, S x → ∀ y, S y → μ x - φ x - (μ y - φ y) ≤ t) → v ≤ t

theorem best_width (h : Best S μ p) : Width S μ h.φ (2 * p) := by
  refine ⟨h.hit,fun t ht => ?_⟩
  have k : Spread S μ h.φ (t / 2) := by
    intro x hx y hy
    linarith [ht x hx y hy]
  linarith [h.least _ _ k]

theorem width_exists {φ : X →L[ℝ] ℝ} (z : S 0) (h : Spread S μ φ p) :
    ∃ v, Width S μ φ v := by
  let R := {t | ∃ x, S x ∧ ∃ y, S y ∧ t = μ x - φ x - (μ y - φ y)}
  have b : BddAbove R := by
    refine ⟨2*p,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact h x hx y hy
  refine ⟨sSup R,fun x hx y hy => le_csSup b ⟨x,hx,y,hy,rfl⟩,fun t ht => ?_⟩
  refine csSup_le ⟨_,0,z,0,z,rfl⟩ ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ht x hx y hy

def Join (S T U : X → Prop) (μ : X → ℝ) (ε : ℝ) :=
  ∀ x, S x → ∀ y, T y → U (x + y) ∧ |μ (x + y) - μ x - μ y| ≤ ε

theorem split_lower_aux (j : Join S T U μ ε) {φ : X →L[ℝ] ℝ}
    (h : Spread U μ φ u) (x x' : X) (hx : S x) (hx' : S x') :
    Spread T μ φ (u + ε - (μ x - φ x - (μ x' - φ x')) / 2) := by
  intro y hy y' hy'
  obtain ⟨a,e⟩ := j x hx y hy
  obtain ⟨b,f⟩ := j x' hx' y' hy'
  have k := h _ a _ b
  rw [map_add,map_add] at k
  linarith only [k,(abs_le.mp e).1,(abs_le.mp f).2]

theorem split_lower (j : Join S T U μ ε) (a : Best S μ p)
    (b : Best T μ q) (c : Best U μ u) : p + q - ε ≤ u := by
  have k : Spread S μ c.φ (u + ε - q) := by
    intro x hx y hy
    linarith [b.least _ _ (split_lower_aux j c.hit x y hx hy)]
  linarith [a.least _ _ k]

theorem osc_lower (j : Join S T U μ ε) (a : Width S μ 0 p)
    (b : Width T μ 0 q) (c : Width U μ 0 u) : p + q ≤ u + 2 * ε := by
  have h : Spread U μ 0 (u / 2) := by
    intro x hx y hy
    linarith [c.bound x hx y hy]
  rw [← le_sub_iff_add_le]
  apply a.least
  intro x hx y hy
  have k := split_lower_aux j h x y hx hy
  have t := b.least _ k
  linarith

/-- The projections of a central split are recovered linearly. -/
structure Pieces (S T U : X → Prop) (μ : X → ℝ) (ε : ℝ) where
  l : X →L[ℝ] X
  r : X →L[ℝ] X
  left : ∀ x, U x → S (l x)
  right : ∀ x, U x → T (r x)
  merge : ∀ x, U x → |μ x - μ (l x) - μ (r x)| ≤ ε

theorem paste_fit (j : Pieces S T U μ ε) {φ ψ : X →L[ℝ] ℝ}
    (a : Spread S μ φ p) (b : Spread T μ ψ q) :
    Spread U μ (φ.comp j.l + ψ.comp j.r) (p + q + ε) := by
  intro x hx y hy
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply]
  linarith only [a _ (j.left _ hx) _ (j.left _ hy), b _ (j.right _ hx) _ (j.right _ hy),
    (abs_le.mp (j.merge x hx)).2,(abs_le.mp (j.merge y hy)).1]

theorem paste (j : Pieces S T U μ ε) (a : Best S μ p)
    (b : Best T μ q) (c : Best U μ u) : u ≤ p + q + ε :=
  c.least _ _ (paste_fit j a.hit b.hit)

theorem glue (j : Pieces S T U μ ε) (a : Best S μ p)
    (b : Width T μ 0 q) (c : Best U μ u) : 2 * u ≤ 2 * p + q + 2 * ε := by
  have k : Spread T μ 0 (q / 2) := by
    intro x hx y hy
    linarith [b.bound x hx y hy]
  linarith [c.least _ _ (paste_fit j a.hit k)]

theorem osc_upper (j : Pieces S T U μ ε) (a : Width S μ 0 p)
    (b : Width T μ 0 q) (c : Width U μ 0 u) : u ≤ p + q + 2 * ε := by
  apply c.least
  intro x hx y hy
  have l := a.bound _ (j.left _ hx) _ (j.left _ hy)
  have r := b.bound _ (j.right _ hx) _ (j.right _ hy)
  simp only [ContinuousLinearMap.zero_apply] at l r ⊢
  linarith only [l,r,(abs_le.mp (j.merge x hx)).2,(abs_le.mp (j.merge y hy)).1]

theorem swap (a : Best S μ p) (b : Best T μ q) (J : X →L[ℝ] X)
    (L : X →L[ℝ] ℝ) (maps : ∀ x, T x → S (J x))
    (odd : ∀ x, T x → |(μ x - μ (J x)) / 2 - L x| ≤ E * ε) :
    q ≤ p + 2 * E * ε := by
  apply b.least (a.φ.comp J + L + L)
  intro x hx y hy
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply]
  linarith only [a.hit _ (maps _ hx) _ (maps _ hy),
    (abs_le.mp (odd x hx)).2,(abs_le.mp (odd y hy)).1]

/-- Only the diagonal threshold projections need to split into pieces. -/
structure Cut (S T U : X → Prop) (μ : X → ℝ) (ε E A : ℝ) where
  diag : X → Prop
  zero : diag 0
  parts : Pieces S T diag μ ε
  D : X →L[ℝ] X
  L : X →L[ℝ] ℝ
  reflect : X → X
  odd : ∀ x, U x → |(μ x - μ (reflect x)) / 2 - L x| ≤ E * ε
  even : ∀ x, U x → ∀ δ : ℝ, 0 < δ → ∃ G : Peeling.Grid diag,
    ‖G.mean - D x‖ ≤ δ ∧ |(μ x + μ (reflect x)) / 2 - G.value μ| ≤ A * ε + δ

theorem grid_center {φ : X →L[ℝ] ℝ} {m : ℝ}
    (h : ∀ x, S x → |μ x - φ x - m| ≤ p) (G : Peeling.Grid S) :
    |G.value μ - φ G.mean - m| ≤ p := by
  have k := G.fit (μ := fun x => μ x - m) (φ := φ) (b := p) (by
    intro x hx
    rw [sub_right_comm]
    exact h x hx)
  unfold Peeling.Grid.value at k ⊢
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,G.total,one_mul] at k
  rw [sub_right_comm]
  exact k

theorem split_upper (j : Cut S T U μ ε E A) (a : Best S μ p)
    (b : Best T μ q) (c : Best U μ u) : u ≤ p + q + (E + A + 1) * ε := by
  let φ := a.φ.comp j.parts.l + b.φ.comp j.parts.r
  obtain ⟨m,hm⟩ := (midpoint j.zero).mp (paste_fit j.parts a.hit b.hit)
  let w := p + q + (E + A + 1) * ε
  have fit (x : X) (hx : U x) : |μ x - (j.L x + φ (j.D x)) - m| ≤ w := by
    by_contra! bad
    let gap := |μ x - (j.L x + φ (j.D x)) - m| - w
    have hg : 0 < gap := sub_pos.mpr bad
    let δ := gap / (‖φ‖ + 2)
    have hd : 0 < δ := by unfold δ; positivity
    have eq : δ * (‖φ‖ + 2) = gap := div_mul_cancel₀ _ (by positivity)
    obtain ⟨G,he,ha⟩ := j.even x hx δ hd
    have hn := (φ.le_opNorm (G.mean - j.D x)).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg φ))
    rw [map_sub,Real.norm_eq_abs] at hn
    have t : |G.value μ - φ G.mean - m| ≤ p + q + ε := grid_center hm G
    have f : |μ x - (j.L x + φ (j.D x)) - m| ≤ w + (‖φ‖ + 1) * δ := by
      unfold w
      apply abs_le.mpr
      constructor
      · linarith only [(abs_le.mp (j.odd x hx)).1,(abs_le.mp ha).1,
          (abs_le.mp t).1,(abs_le.mp hn).1]
      · linarith only [(abs_le.mp (j.odd x hx)).2,(abs_le.mp ha).2,
          (abs_le.mp t).2,(abs_le.mp hn).2]
    unfold gap at eq
    linarith only [eq,hd,f]
  apply c.least (j.L + φ.comp j.D)
  intro x hx y hy
  change μ x - (j.L x + φ (j.D x)) - (μ y - (j.L y + φ (j.D y))) ≤ 2 * w
  linarith only [(abs_le.mp (fit x hx)).2,(abs_le.mp (fit y hy)).1]

end EMG.CornerPrice
