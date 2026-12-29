import EffectiveMackeyGleason.Assembly
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace EMG.Center
open Finset

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n : ℕ} {F : X → ℝ} {T u J m : ℝ}

/-- A finite central decomposition with the sup norm on the blocks. -/
structure Blocks (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) where
  p : Fin n → X →ₗ[ℝ] X
  split : ∀ x, ∑ i, p i x = x
  idem : ∀ i x, p i (p i x) = p i x
  disjoint : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0
  contract : ∀ i x, ‖p i x‖ ≤ ‖x‖
  unit : ∀ x, (∀ i, ‖p i x‖ ≤ 1) → ‖x‖ ≤ 1

variable (D : Blocks X n)

/-- Only the instance of (2) for the commuting family of blocks of one
element. The witness may depend on that element. -/
def LocalApprox (F : X → ℝ) (u : ℝ) : Prop :=
  ∀ x : X, ∃ L : X →ₗ[ℝ] ℝ, |F x - L x| ≤ 2*u*‖x‖ ∧
    ∀ i, |F (D.p i x) - L (D.p i x)| ≤ 2*u*‖D.p i x‖

/-- A functional on a local subspace containing the blocks suffices.
The algebraic extension is never evaluated outside that subspace. -/
theorem localApprox_of_subspace
    (h : ∀ x : X, ∃ (S : Submodule ℝ X) (L : S →ₗ[ℝ] ℝ),
      (∀ i, D.p i x ∈ S) ∧ ∀ v : S, |F v - L v| ≤ 2*u*‖(v : X)‖) :
    LocalApprox D F u := by
  intro x
  obtain ⟨S,L,hs,hl⟩ := h x
  obtain ⟨G,hg⟩ := L.exists_extend
  have bound (v : X) (hv : v ∈ S) : |F v - G v| ≤ 2*u*‖v‖ := by
    rw [← hg] at hl
    exact hl ⟨v,hv⟩
  have hx : x ∈ S := D.split x ▸ (show (∑ i, D.p i x) ∈ S from
    S.sum_mem fun i _ => hs i)
  exact ⟨G,bound x hx,fun i => bound _ (hs i)⟩

theorem project_sum (a : Fin n → X) (i : Fin n) :
    D.p i (∑ j, D.p j (a j)) = D.p i (a i) := by
  rw [map_sum, sum_eq_single i, D.idem]
  · exact fun j _ h => D.disjoint i j (Ne.symm h) _
  · simp

theorem sum_unit (a : Fin n → X) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖∑ j, D.p j (a j)‖ ≤ 1 := by
  apply D.unit
  intro i
  rw [project_sum]
  exact (D.contract i _).trans (ha i)

theorem block_error (hu : 0 ≤ u) (h : LocalApprox D F u) (x : X) :
    |F x - ∑ i, F (D.p i x)| ≤ 2*((n : ℝ)+1)*u*‖x‖ := by
  obtain ⟨L, hx, hi⟩ := h x
  have e : |∑ i, (F (D.p i x) - L (D.p i x))| ≤ ∑ _ : Fin n, 2*u*‖x‖ :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (hi i).trans (mul_le_mul_of_nonneg_left (D.contract i x) (by positivity)))
  rw [sum_sub_distrib, ← map_sum, D.split, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at e
  have a := abs_le.mp hx
  have b := abs_le.mp e
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem projected_defect (i : Fin n) (x y : X) :
    defect (F ∘ D.p i) x y = defect F (D.p i x) (D.p i y) := by
  simp only [defect, Function.comp_apply, map_add]

theorem glue (hu : 0 ≤ u) (cap : (n : ℝ) ≤ J) (h : LocalApprox D F u)
    (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |defect F x y - ∑ i, defect (F ∘ D.p i) x y| ≤ 8*(J+1)*u := by
  have err (v : X) (r : ℝ) (hv : ‖v‖ ≤ r) :=
    abs_le.mp ((block_error D hu h v).trans
      (mul_le_mul_of_nonneg_left hv (by positivity)))
  have a := err x 1 hx
  have b := err y 1 hy
  have c := err (x+y) (1+1) ((norm_add_le _ _).trans (add_le_add hx hy))
  have d := mul_le_mul_of_nonneg_right cap hu
  simp only [defect, Function.comp_apply, sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def ballValues (F : X → ℝ) : Set ℝ :=
  {t | ∃ x y : X, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ |defect F x y| = t}

def cost (F : X → ℝ) : ℝ := sSup (ballValues F)

omit [NormedSpace ℝ X] in
theorem cost_least (ht : OnBall F T) : IsLeast {t | OnBall F t} (cost F) := by
  constructor
  · intro x y hx hy
    apply le_csSup (s := ballValues F) _ ⟨x,y,hx,hy,rfl⟩
    refine ⟨T, ?_⟩
    rintro _ ⟨v,w,hv,hw,rfl⟩
    exact ht v w hv hw
  · intro t h
    apply csSup_le (s := ballValues F) ⟨_,0,0,by simp,by simp,rfl⟩
    rintro _ ⟨v,w,hv,hw,rfl⟩
    exact h v w hv hw

theorem projected_bound (ht : OnBall F T) (i : Fin n) :
    OnBall (F ∘ D.p i) T := by
  intro x y hx hy
  rw [projected_defect]
  exact ht _ _ ((D.contract i x).trans hx) ((D.contract i y).trans hy)

/-- These are exactly the costs of the restricted unit balls, not just
upper bounds obtained by testing the ambient ball. -/
theorem restricted_least (ht : OnBall F T) (i : Fin n) :
    IsLeast {t | ∀ x y, D.p i x = x → D.p i y = y → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |defect F x y| ≤ t} (cost (F ∘ D.p i)) := by
  have a := cost_least (projected_bound D ht i)
  constructor
  · intro x y ex ey hx hy
    have b := a.1 x y hx hy
    rwa [projected_defect, ex, ey] at b
  · intro t h
    apply a.2
    intro x y hx hy
    rw [projected_defect]
    exact h _ _ (D.idem i x) (D.idem i y)
      ((D.contract i x).trans hx) ((D.contract i y).trans hy)

theorem defect_neg (hf : Homog F) (x y : X) :
    defect F (-x) (-y) = -defect F x y := by
  rw [defect, ← neg_add, homog_neg hf, homog_neg hf, homog_neg hf, defect]
  ring

/-- No continuity or attainment is needed: a failed approximation
would give a strictly smaller upper bound. -/
theorem signed_approx (hf : Homog F) (ht : OnBall F T) {ε : ℝ} (he : 0 < ε) :
    ∃ x y : X, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ cost F ≤ defect F x y + ε := by
  have near : ∃ x y : X, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ cost F - ε < |defect F x y| := by
    by_contra! bad
    have b := (cost_least ht).2 (show OnBall F (cost F - ε) from bad)
    linarith
  obtain ⟨x,y,hx,hy,h⟩ := near
  rcases le_total 0 (defect F x y) with hp | hn
  · rw [abs_of_nonneg hp] at h
    exact ⟨x,y,hx,hy,by linarith⟩
  · rw [abs_of_nonpos hn] at h
    refine ⟨-x,-y,by simpa,by simpa,?_⟩
    rw [defect_neg hf]
    linarith

theorem signed_sum (ht : OnBall F T) (hu : 0 ≤ u) (cap : (n : ℝ) ≤ J)
    (h : LocalApprox D F u) (a b : Fin n → X)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ∑ i, defect (F ∘ D.p i) (a i) (b i) ≤ T + 8*(J+1)*u := by
  let x := ∑ j, D.p j (a j)
  let y := ∑ j, D.p j (b j)
  have hx : ‖x‖ ≤ 1 := sum_unit D a ha
  have hy : ‖y‖ ≤ 1 := sum_unit D b hb
  have eq : ∑ i, defect (F ∘ D.p i) x y =
      ∑ i, defect (F ∘ D.p i) (a i) (b i) := by
    apply sum_congr rfl
    intro i _
    rw [projected_defect, projected_defect, show D.p i x = _ from project_sum D a i,
      show D.p i y = _ from project_sum D b i]
  have g := (abs_le.mp (glue D hu cap h x y hx hy)).1
  rw [eq] at g
  linarith [(abs_le.mp (ht x y hx hy)).2]

theorem directSum (hf : Homog F) (ht : OnBall F T) (hu : 0 ≤ u)
    (cap : (n : ℝ) ≤ J) (h : LocalApprox D F u) :
    ∑ i, cost (F ∘ D.p i) ≤ T + 8*(J+1)*u := by
  apply le_of_forall_pos_le_add
  intro ε he
  let r := ε / ((n : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  have near (i : Fin n) := signed_approx
    (show Homog (F ∘ D.p i) by
      intro t x
      simp only [Function.comp_apply, map_smul]
      exact hf t _)
    (projected_bound D ht i) hr
  choose a b ha hb hab using near
  have approx := sum_le_sum (s := univ) (fun i _ => hab i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at approx
  have scale : r * ((n : ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith [signed_sum D ht hu cap h a b ha hb]

/-- The tree estimate is supplied only for the tested pair. -/
theorem pieces (hf : Homog F) (ht : OnBall F T) (hu : 0 ≤ u)
    (cap : (n : ℝ) ≤ J) (h : LocalApprox D F u)
    (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (tree : ∀ i, |defect F (D.p i x) (D.p i y)| ≤
      cost (F ∘ D.p i) / 2^20 + 2^40 * m^4 * u) :
    Nonempty (Pieces (defect F x y) T u m J) := by
  refine ⟨{ count := n
            cap := cap
            values := fun i => defect (F ∘ D.p i) x y
            costs := fun i => cost (F ∘ D.p i)
            directSum := directSum D hf ht hu cap h
            glue := glue D hu cap h x y hx hy
            tree := ?_ }⟩
  intro i
  rw [projected_defect]
  exact tree i

/-- Pair-dependent partitions are allowed. The global least bound is
constructed from growth, independently of all partition choices. -/
theorem finiteTree {B : ℝ} (hf : Homog F) (hb : 0 ≤ B) (hg : Growth F B)
    (hu : 0 ≤ u)
    (part : ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∃ (k : ℕ) (E : Blocks X k), (k : ℝ) ≤ J ∧ LocalApprox E F u ∧
        ∀ i, |defect F (E.p i x) (E.p i y)| ≤
          cost (F ∘ E.p i) / 2^20 + 2^40 * m^4 * u) :
    FiniteTree F u m J := by
  have least := cost_least (ball_cost hb hg)
  refine ⟨cost F, least, ?_⟩
  intro x y hx hy
  obtain ⟨k,E,cap,h,tree⟩ := part x y hx hy
  exact pieces E hf least.1 hu cap h x y hx hy tree


end EMG.Center
