import Mathlib.Tactic

/-! Successive coordinate removal by telescoping sign changes and
pulling a fixed functional back through convex threshold averages. -/
noncomputable section
namespace EMG.Peeling
open Finset

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : X → ℝ} {B A ε : ℝ} {n : ℕ}

def odd (μ : X → ℝ) (T : X → X) (x : X) := (μ x - μ (T x)) / 2

def pair (μ : X → ℝ) (T F : X → X) (x : X) :=
  (odd μ T x - odd μ T (F x)) / 2

def walk (F : ℕ → X → X) (x : X) : ℕ → X
  | 0 => x
  | k + 1 => F k (walk F x k)

/-- The starting axis is reflected by T and the other axes by F.
Each fitted entry is unchanged by the preceding flips. -/
structure Row (μ : X → ℝ) (n : ℕ) (B ε : ℝ) where
  valid : X → Prop
  T : X → X
  F : ℕ → X → X
  term : ℕ → X →L[ℝ] ℝ
  preserve : ∀ k < n, ∀ x, valid x → valid (F k x)
  reflect : ∀ x, valid x → walk F x n = T x
  twice : ∀ x, valid x → T (T x) = x
  stable : ∀ j < n, ∀ k < j, ∀ x, valid x → term j (F k x) = term j x
  localFit : ∀ j < n, ∀ x, valid x → |pair μ T (F j) x - term j x| ≤ B * ε

namespace Row
variable (R : Row μ n B ε)

def linear := ∑ j ∈ range n, R.term j

theorem valid_walk {x : X} (hx : R.valid x) (k : ℕ) (hk : k ≤ n) :
    R.valid (walk R.F x k) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact R.preserve k hk _ (ih (by omega))

theorem unchanged {x : X} (hx : R.valid x) {j : ℕ} (hj : j < n)
    (k : ℕ) (hk : k ≤ j) : R.term j (walk R.F x k) = R.term j x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk, R.stable j hj k hk _ (R.valid_walk hx k (by omega)), ih (by omega)]

theorem telescope {x : X} (hx : R.valid x) :
    ∑ j ∈ range n, pair μ R.T (R.F j) (walk R.F x j) = odd μ R.T x := by
  simp only [pair, ← Finset.sum_div]
  rw [show (∑ j ∈ range n, (odd μ R.T (walk R.F x j) -
      odd μ R.T (R.F j (walk R.F x j)))) =
      odd μ R.T (walk R.F x 0) - odd μ R.T (walk R.F x n) from
      Finset.sum_range_sub' (fun j => odd μ R.T (walk R.F x j)) n,
      R.reflect x hx, walk, odd, odd, R.twice x hx]
  ring

theorem estimate {x : X} (hx : R.valid x) :
    |odd μ R.T x - R.linear x| ≤ n * B * ε := by
  rw [← R.telescope hx, linear, ContinuousLinearMap.sum_apply, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range n, B * ε := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [← R.unchanged hx hj' j le_rfl]
      exact R.localFit j hj' _ (R.valid_walk hx j hj'.le)
    _ = _ := by simp [mul_assoc]

end Row

/-- A finite convex threshold table, with no regularity required of the data. -/
structure Grid (S : X → Prop) where
  count : ℕ
  w : Fin count → ℝ
  y : Fin count → X
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  mem : ∀ i, S (y i)

namespace Grid
variable {S : X → Prop} (G : Grid S)

def mean : X := ∑ i, G.w i • G.y i
def value (μ : X → ℝ) := ∑ i, G.w i * μ (G.y i)

theorem fit {φ : X →L[ℝ] ℝ} {b : ℝ} (h : ∀ x, S x → |μ x - φ x| ≤ b) :
    |G.value μ - φ G.mean| ≤ b := by
  simp only [value,mean,map_sum,map_smul,smul_eq_mul,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, G.w i * b := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (G.pos i)]
      exact mul_le_mul_of_nonneg_left (h _ (G.mem i)) (G.pos i)
    _ = b := by rw [← sum_mul,G.total,one_mul]

end Grid

/-- Split off the already processed block. The three merge errors
are charged with weights one half, one half and one. -/
theorem glue {a b u v t s c : ℝ}
    (left : |a - c - u| ≤ ε) (right : |b - c - v| ≤ ε)
    (mesh : |t - c - s| ≤ ε) (even : |(u + v) / 2 - s| ≤ A * ε) :
    |(a + b) / 2 - t| ≤ (A + 2) * ε := by
  obtain ⟨l₁,h₁⟩ := abs_le.mp left
  obtain ⟨l₂,h₂⟩ := abs_le.mp right
  obtain ⟨l₃,h₃⟩ := abs_le.mp mesh
  obtain ⟨l₄,h₄⟩ := abs_le.mp even
  apply abs_le.mpr
  constructor <;> linarith

/-- The row is evaluated only on the unprocessed block. D is the
linear compression of the full input, including the processed block. -/
structure Step (μ : X → ℝ) (S U : X → Prop) (n : ℕ) (B A ε : ℝ) where
  row : Row μ n B ε
  rest : X →L[ℝ] X
  D : X →L[ℝ] X
  valid : ∀ x, S x → row.valid (rest x)
  merge : ∀ x, S x → |μ x - μ (x - rest x) - μ (rest x)| ≤ ε
  threshold : ∀ x, S x → ∀ δ : ℝ, 0 < δ → ∃ G : Grid U, ∃ s : ℝ,
    ‖G.mean - D x‖ ≤ δ ∧
    |G.value μ - μ (x - rest x) - s| ≤ ε ∧
    |(μ (rest x) + μ (row.T (rest x))) / 2 - s| ≤ A * ε + δ

variable {S U : X → Prop} (H : Step μ S U n B A ε)

def pull (φ : X →L[ℝ] ℝ) := H.row.linear.comp H.rest + φ.comp H.D

theorem pull_fit {φ : X →L[ℝ] ℝ} {b : ℝ} (h : ∀ x, U x → |μ x - φ x| ≤ b)
    (x : X) (hx : S x) :
    |μ x - pull H φ x| ≤ b + (n * B + A + 2) * ε := by
  have o := H.row.estimate (H.valid x hx)
  unfold odd at o
  have m := H.merge x hx
  change |μ x - (H.row.linear (H.rest x) + φ (H.D x))| ≤ _
  by_contra! bad
  let gap := |μ x - (H.row.linear (H.rest x) + φ (H.D x))| - (b + (n * B + A + 2) * ε)
  have hg : 0 < gap := sub_pos.mpr bad
  let δ := gap / (‖φ‖ + 2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨G,s,hD,hm,he⟩ := H.threshold x hx δ hd
  have ht := G.fit h
  have hn := (φ.le_opNorm (G.mean - H.D x)).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg φ))
  rw [map_sub,Real.norm_eq_abs] at hn
  have eq : δ * (‖φ‖ + 2) = gap := div_mul_cancel₀ _ (by positivity)
  have bound : |μ x - (H.row.linear (H.rest x) + φ (H.D x))| ≤
      b + (n * B + A + 2) * ε + (‖φ‖ + 1) * δ := by
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp o).1,(abs_le.mp m).1,(abs_le.mp he).1,
        (abs_le.mp hm).2,(abs_le.mp ht).1,(abs_le.mp hn).1]
    · linarith only [(abs_le.mp o).2,(abs_le.mp m).2,(abs_le.mp he).2,
        (abs_le.mp hm).1,(abs_le.mp ht).2,(abs_le.mp hn).2]
  unfold gap at eq
  linarith only [eq,hd,bound]

/-- The first stage is the final diagonal algebra. Higher indices
have one more unprocessed axis, so the induction builds the fit backwards. -/
def Schedule (μ : X → ℝ) (S : ℕ → X → Prop) (n : ℕ) (B A ε : ℝ) :=
  ∀ k < n, Nonempty (Step μ (S (k + 1)) (S k) (k + 1) B A ε)

def Fits (μ : X → ℝ) (S : X → Prop) (b : ℝ) :=
  ∃ φ : X →L[ℝ] ℝ, ∀ x, S x → |μ x - φ x| ≤ b

theorem construct {S : ℕ → X → Prop} (steps : Schedule μ S n B A ε)
    (diag : Fits μ (S 0) (29 * ε)) :
    Fits μ (S n) (((n : ℝ) * (n + 1) / 2 * B + n * (A + 2) + 29) * ε) := by
  induction n with
  | zero => simpa using diag
  | succ k ih =>
    obtain ⟨φ,hφ⟩ := ih (fun i hi => steps i (by omega))
    obtain ⟨H⟩ := steps k (by omega)
    refine ⟨pull H φ,fun x hx => ?_⟩
    convert pull_fit H hφ x hx using 1
    push_cast
    ring

theorem five_six {S : ℕ → X → Prop} (steps : Schedule μ S 5 215 145 ε)
    (diag : Fits μ (S 0) (29 * ε)) : Fits μ (S 5) (3989 * ε) := by
  have h := construct steps diag
  norm_num at h
  exact h

theorem three_four {S : ℕ → X → Prop} {P L C : ℝ}
    (steps : Schedule μ S 3 (1 + P + 18 + L) (2 * (4 + C)) ε)
    (diag : Fits μ (S 0) (29 * ε)) :
    Fits μ (S 3) ((6 * (1 + P + 18 + L) + 3 * (2 * (4 + C) + 2) + 29) * ε) := by
  have h := construct steps diag
  norm_num at h ⊢
  exact h

end EMG.Peeling
