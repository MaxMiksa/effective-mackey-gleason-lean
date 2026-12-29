import EffectiveMackeyGleason.PeelingFit
import EffectiveMackeyGleason.FinalCosts
import EffectiveMackeyGleason.Spectral

/-! Construction of the two low-order bands from local position data.
The processed part of a projection is carried unchanged through each grid. -/
noncomputable section
namespace EMG.Peeling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S U : X → Prop} {μ : X → ℝ} {A B ε : ℝ} {n : ℕ}

namespace Grid
variable (G : Grid S) {a : X}

def shift (a : X) (h : ∀ i, U (a + G.y i)) : Grid U where
  count := G.count
  w := G.w
  y i := a + G.y i
  pos := G.pos
  total := G.total
  mem := h

theorem shift_mean (h : ∀ i, U (a + G.y i)) :
    (G.shift a h).mean = a + G.mean := by
  simp only [mean,shift,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,G.total,one_smul]

omit [NormedSpace ℝ X] in
theorem shift_value (h : ∀ i, U (a + G.y i))
    (e : ∀ i, |μ (a + G.y i) - μ a - μ (G.y i)| ≤ ε) :
    |(G.shift a h).value μ - μ a - G.value μ| ≤ ε := by
  have t : |∑ i, G.w i * (μ (a + G.y i) - μ a - μ (G.y i))| ≤ ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, G.w i * ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (G.pos i)]
        exact mul_le_mul_of_nonneg_left (e i) (G.pos i)
      _ = ε := by rw [← Finset.sum_mul,G.total,one_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,G.total,one_mul] at t
  exact t

end Grid

/-- The threshold grid lives in the unprocessed corner. The same
processed block is orthogonal to every threshold in the grid. -/
structure Mesh (μ : X → ℝ) (S U : X → Prop) (V : X → Prop)
    (T : X → X) (A ε : ℝ) where
  rest : X →L[ℝ] X
  even : X →L[ℝ] X
  valid : ∀ x, S x → V (rest x)
  merge : ∀ x, S x → |μ x - μ (x - rest x) - μ (rest x)| ≤ ε
  grid : ∀ x, S x → ∀ δ : ℝ, 0 < δ → ∃ G : Grid V,
    (∀ i, U (x - rest x + G.y i)) ∧
    (∀ i, |μ (x - rest x + G.y i) - μ (x - rest x) - μ (G.y i)| ≤ ε) ∧
    ‖G.mean - even (rest x)‖ ≤ δ ∧
    |(μ (rest x) + μ (T (rest x))) / 2 - G.value μ| ≤ A * ε + δ

def stage (R : Row μ n B ε) (H : Mesh μ S U R.valid R.T A ε) :
    Step μ S U n B A ε where
  row := R
  rest := H.rest
  D := ContinuousLinearMap.id ℝ X - H.rest + H.even.comp H.rest
  valid := H.valid
  merge := H.merge
  threshold := by
    intro x hx δ hd
    obtain ⟨G,h,m,t,k⟩ := H.grid x hx δ hd
    refine ⟨G.shift _ h,G.value μ,?_,G.shift_value h m,k⟩
    rw [G.shift_mean]
    change ‖x - H.rest x + G.mean - (x - H.rest x + H.even (H.rest x))‖ ≤ δ
    rwa [add_sub_add_left_eq_sub]

/-- Sign data before any choice of fitted functionals. -/
structure Signs (X : Type*) (n : ℕ) where
  valid : X → Prop
  T : X → X
  F : ℕ → X → X
  preserve : ∀ k < n, ∀ x, valid x → valid (F k x)
  reflect : ∀ x, valid x → walk F x n = T x
  twice : ∀ x, valid x → T (T x) = x

def Position (R : Signs X n) (μ : X → ℝ) (j : ℕ) (B ε : ℝ) :=
  ∃ φ : X →L[ℝ] ℝ, (∀ k < j, ∀ x, R.valid x → φ (R.F k x) = φ x) ∧
    ∀ x, R.valid x → |pair μ R.T (R.F j) x - φ x| ≤ B * ε

theorem make_stage (R : Signs X n) (H : Mesh μ S U R.valid R.T A ε)
    (pos : ∀ j < n, Position R μ j B ε) :
    Nonempty (Step μ S U n B A ε) := by
  choose! φ stable fit using pos
  exact ⟨stage ⟨R.valid,R.T,R.F,φ,R.preserve,R.reflect,R.twice,stable,fit⟩ H⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {mode : Final.Mode} {realCase : Bool} {J : Y → ℝ} {W : Y → Prop}

def DirectionData (realCase : Bool) (mode : Final.Mode) (W : Y → Prop) (J : Y → ℝ)
    (ε : ℝ) : Prop :=
  if realCase then Nonempty (Directions W J (Final.complexTwo mode) (Final.realTwo mode) ε)
  else Fits J W (Final.complexTwo mode * ε)

theorem direction_fit (h : DirectionData realCase mode W J ε) :
    Fits J W (Final.axes realCase mode * ε) := by
  cases realCase
  · exact h
  · obtain ⟨D⟩ := h
    exact directions D

/-- The two-coordinate equal-amplitude lines yield a fixed half-difference. -/
theorem complex_directions {plus minus : Y → X} {ψ : X →L[ℝ] ℝ}
    (C : Y →L[ℝ] X) (e : ∀ y, W y → C y = (1/2 : ℝ) • (plus y - minus y))
    (a : ∀ y, W y → |μ (plus y) - ψ (plus y)| ≤ Final.complexTwo mode * ε)
    (b : ∀ y, W y → |μ (minus y) - ψ (minus y)| ≤ Final.complexTwo mode * ε) :
    DirectionData false mode W (fun y => (μ (plus y) - μ (minus y)) / 2) ε := by
  refine ⟨ψ.comp C,fun y hy => ?_⟩
  rw [ContinuousLinearMap.comp_apply,e y hy,map_smul,map_sub,smul_eq_mul,one_div,
    inv_mul_eq_div]
  exact half_difference (a y hy) (b y hy)

theorem low_position (R : Signs X n) (j : ℕ) (C : X →L[ℝ] Y)
    (stable : ∀ k < j, ∀ x, R.valid x → C (R.F k x) = C x)
    (h : DirectionData realCase mode W J ε)
    (col : ∀ x, R.valid x → Nonempty (Column W J (C x)
      (pair μ R.T (R.F j) x) (Final.rankOne mode) ε)) :
    Position R μ j (Final.position realCase mode) ε := by
  obtain ⟨φ,hφ⟩ := direction_fit h
  refine ⟨φ.comp C,?_,?_⟩
  · intro k hk x hx
    simp only [ContinuousLinearMap.comp_apply,stable k hk x hx]
  · intro x hx
    exact fixed_entry (φ := φ) (S := W) (μ := J) hφ (col x hx).some

/-- Either band can be padded with zero axes; the top predicate is
the full projection predicate, the bottom one is the diagonal. -/
structure Band (M : Spectrum X) (μ : X → ℝ) (n : ℕ) (B A ε : ℝ) where
  level : ℕ → X → Prop
  top : ∀ x, M.proj x → level n x
  diag : Fits μ (level 0) (29 * ε)
  signs : ∀ k < n, Signs X (k + 1)
  positions : ∀ k, ∀ hk : k < n, ∀ j < k + 1, Position (signs k hk) μ j B ε
  mesh : ∀ k, ∀ hk : k < n, Mesh μ (level (k + 1)) (level k)
    (signs k hk).valid (signs k hk).T A ε

variable {M : Spectrum X}

theorem band_fit (H : Band M μ n B A ε) :
    ∃ φ, EMG.Fits M μ φ (((n : ℝ) * (n + 1) / 2 * B + n * (A + 2) + 29) * ε) := by
  have steps : Schedule μ H.level n B A ε :=
    fun k hk => make_stage _ (H.mesh k hk) (H.positions k hk)
  obtain ⟨φ,hφ⟩ := construct steps H.diag
  exact ⟨φ,fun x hx => hφ x (H.top x hx)⟩

theorem low (H : Band M μ 3 (Final.position realCase mode)
    (2 * (4 + Final.two realCase mode)) ε) :
    ∃ φ, EMG.Fits M μ φ (Final.low realCase mode * ε) := by
  have t := band_fit H
  norm_num [Final.low] at t ⊢
  exact t

theorem middle (H : Band M μ 5 Final.rectangle (Final.regroup + 2) ε) :
    ∃ φ, EMG.Fits M μ φ (Final.middle * ε) := by
  have t := band_fit H
  norm_num [Final.middle] at t ⊢
  exact t

end EMG.Peeling
