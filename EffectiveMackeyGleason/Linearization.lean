import EffectiveMackeyGleason.Equivalence
import Mathlib.Analysis.Convex.Cone.Extension

noncomputable section
namespace EMG
open LinearMap
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def mass (l : List X) := (l.map fun x => ‖x‖).sum

def Balanced (F : X → ℝ) (K : ℝ) : Prop :=
  ∀ l : List X, l.sum = 0 → |(l.map F).sum| ≤ K * mass l

/-- The cone consists of all upper prices of finite decompositions. -/
theorem linearize {F : X → ℝ} {K : ℝ} (h : Homog F) (b : Balanced F K) :
    ∃ f : X →ₗ[ℝ] ℝ, Growth (fun x => F x - f x) K := by
  let cost := fun x => F x + K * ‖x‖
  have total (l : List X) : (l.map cost).sum = (l.map F).sum + K * mass l := by
    induction l with
    | nil => simp [mass]
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp only [mass, List.map_cons, List.sum_cons, cost]
      ring
  have scale (c : ℝ) (hc : 0 < c) (l : List X) :
      (l.map (fun x => c • x)).sum = c • l.sum ∧
      ((l.map (fun x => c • x)).map cost).sum = c * (l.map cost).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih.1, ih.2, smul_add]
      refine ⟨trivial, ?_⟩
      unfold cost
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      ring
  let s : ConvexCone ℝ (X × ℝ) :=
    { carrier := {p | ∃ l : List X, l.sum = p.1 ∧ (l.map cost).sum ≤ p.2}
      smul_mem' := by
        rintro c hc p ⟨l,hl,hc'⟩
        exact ⟨l.map (fun x => c • x), (scale c hc l).1.trans (congrArg (c • ·) hl),
          (scale c hc l).2.le.trans (mul_le_mul_of_nonneg_left hc' hc.le)⟩
      add_mem' := by
        rintro x ⟨l,hl,bl⟩ y ⟨r,hr,br⟩
        exact ⟨l ++ r, by simp [hl,hr], by simpa using add_le_add bl br⟩ }
  let p := (snd ℝ X ℝ).toPMap (ker (fst ℝ X ℝ))
  have nonneg : ∀ x : p.domain, x.val ∈ s → 0 ≤ p x := by
    rintro ⟨⟨x,t⟩,hx⟩ ⟨l,hl,ht⟩
    change x = 0 at hx
    change l.sum = x at hl
    change (l.map cost).sum ≤ t at ht
    change 0 ≤ t
    rw [total] at ht
    linarith [(abs_le.mp (b l (hl.trans hx))).1]
  have dense : ∀ y : X × ℝ, ∃ x : p.domain, (x : X × ℝ) + y ∈ s := by
    rintro ⟨y,t⟩
    exact ⟨⟨(0,cost y - t),rfl⟩, [y], by simp, by simp⟩
  obtain ⟨g,he,hg⟩ := riesz_extension s p nonneg dense
  have hg' (t : ℝ) : g (0,t) = t := he ⟨(0,t),rfl⟩
  let f := -g.comp (inl ℝ X ℝ)
  have up (x : X) : f x ≤ F x + K * ‖x‖ := by
    change -g (x,0) ≤ cost x
    have h₁ := hg (x,cost x) ⟨[x],by simp,by simp⟩
    rw [show (x,cost x) = (x,0) + (0,cost x) by simp, map_add, hg'] at h₁
    linarith
  refine ⟨f, ?_⟩
  intro x
  change |F x - f x| ≤ _
  have hn := up (-x)
  rw [map_neg, homog_neg h, norm_neg] at hn
  exact abs_le.mpr ⟨by linarith [up x], by linarith⟩

theorem continuous_fit {F : X → ℝ} {B K : ℝ} (h : Homog F)
    (b : Balanced F K) (g : Growth F B) :
    ∃ f : X →L[ℝ] ℝ, Growth (fun x => F x - f x) K := by
  obtain ⟨f,hf⟩ := linearize h b
  have bd (x : X) : ‖f x‖ ≤ (B + K) * ‖x‖ := by
    rw [Real.norm_eq_abs, add_mul]
    have h₁ := abs_le.mp (hf x)
    dsimp only at h₁
    have h₂ := abs_le.mp (g x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨f.mkContinuous _ bd,hf⟩

/-- A row of a graph flow is merged by equal-depth binary additions. -/
inductive Row (X : Type*) : ℕ → Type _
  | leaf : X → Row X 0
  | join {n} : Row X n → Row X n → Row X (n+1)

def root : {n : ℕ} → Row X n → X
  | _, .leaf x => x
  | _, .join l r => root l + root r

def leaves (f : X → ℝ) : {n : ℕ} → Row X n → ℝ
  | _, .leaf x => f x
  | _, .join l r => leaves f l + leaves f r

omit [NormedSpace ℝ X] in
theorem row_cost {q : ℝ} {F : X → ℝ} (a : Quasi F q) (hq : 0 ≤ q)
    {n : ℕ} (r : Row X n) :
    ‖root r‖ ≤ leaves (fun x => ‖x‖) r ∧ |F (root r) - leaves F r| ≤ n * q * leaves (fun x => ‖x‖) r := by
  induction r with
  | leaf x => simp [leaves,root]
  | @join n l r hl hr =>
    simp only [root, leaves, Nat.cast_add, Nat.cast_one]
    refine ⟨(norm_add_le _ _).trans (add_le_add hl.1 hr.1), ?_⟩
    have h := abs_le.mp ((a (root l) (root r)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hl.1 hr.1) hq))
    unfold defect at h
    have L := abs_le.mp hl.2
    have R := abs_le.mp hr.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Normalized finite routing input. The root relation records only splitting
on rays. The leaf relation records the two orientations of each edge. -/
def Routing (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (d : ℝ) : Prop :=
  ∀ l : List X, l.sum = 0 → ∀ η : ℝ, 0 < η →
    ∃ rows : List (Row X 5),
      (∀ f : X → ℝ, Homog f → (rows.map root |>.map f).sum = (l.map f).sum) ∧
      (∀ f : X → ℝ, (∀ x, f (-x) = -f x) → (rows.map (leaves f)).sum = 0) ∧
      (rows.map (leaves (fun x => ‖x‖))).sum ≤ 32 * d * mass l + η

theorem graph_balance {F : X → ℝ} {q d : ℝ} (rt : Routing X d) (h : Homog F)
    (a : Quasi F q) (hq : 0 ≤ q) : Balanced F (5 * 32 * d * q) := by
  intro l hl
  have bound (rows : List (Row X 5)) :
      |(rows.map root |>.map F).sum - (rows.map (leaves F)).sum| ≤
        5*q*(rows.map (leaves (fun x => ‖x‖))).sum := by
    induction rows with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have A := abs_le.mp (row_cost a hq r).2
      norm_num at A
      have H := abs_le.mp ih
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : 0 < 5*q + 1 := by positivity
  obtain ⟨rows,u,v,w⟩ := rt l hl (ε/(5*q+1)) (by positivity)
  have H := (bound rows).trans (mul_le_mul_of_nonneg_left w (by positivity))
  rw [u F h, v F (homog_neg h), sub_zero] at H
  have e := (div_mul_cancel₀ ε hp.ne')
  have e' : 0 ≤ ε / (5*q+1) := by positivity
  linarith

theorem graph_kzero {d : ℝ} (hd : 0 ≤ d) (rt : Routing X d) : Kzero X (5 * 32 * d) := by
  refine ⟨by positivity, ?_⟩
  intro F B q h g hq a
  exact continuous_fit h (graph_balance rt h a hq) g

end EMG
