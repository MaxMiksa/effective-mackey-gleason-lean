import EffectiveMackeyGleason.Constants
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Local upper values and preservation of oscillation on pairs of orthogonal lines. -/
noncomputable section
namespace EMG.SharedLine

variable {Y : Type*} [MetricSpace Y] {f : Y → ℝ} {B R : ℝ}

/-- Bounds on whole neighbourhoods, including their centres. -/
def localBounds (f : Y → ℝ) (x : Y) : Set ℝ :=
  {c | ∃ r : ℝ, 0 < r ∧ ∀ y, dist x y < r → f y ≤ c}

def upper (f : Y → ℝ) (x : Y) : ℝ := sInf (localBounds f x)

theorem localLower (f : Y → ℝ) (x : Y) : f x ∈ lowerBounds (localBounds f x) := by
  rintro c ⟨r,hr,h⟩
  exact h x (by simpa using hr)

theorem boundedLocal (hb : ∀ y, |f y| ≤ B) (x : Y) : B ∈ localBounds f x :=
  ⟨1,one_pos,fun y _ => (abs_le.mp (hb y)).2⟩

theorem upper_le {x : Y} {c : ℝ} (h : c ∈ localBounds f x) : upper f x ≤ c :=
  csInf_le ⟨_,localLower f x⟩ h

theorem le_upper (hb : ∀ y, |f y| ≤ B) (x : Y) : f x ≤ upper f x :=
  le_csInf ⟨_,boundedLocal hb x⟩ (localLower f x)

theorem near_upper (hb : ∀ y, |f y| ≤ B) {x : Y} {c : ℝ} (h : upper f x < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist x y < r → f y ≤ c := by
  obtain ⟨b,⟨r,hr,hrb⟩,hbc⟩ := exists_lt_of_csInf_lt ⟨_,boundedLocal hb x⟩ h
  exact ⟨r,hr,fun y hy => (hrb y hy).trans hbc.le⟩

theorem approach (f : Y → ℝ) (x : Y) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    ∃ y, dist x y < r ∧ upper f x - δ < f y := by
  by_contra! hn
  have := upper_le (f := f) (x := x) (c := upper f x - δ) ⟨r,hr,hn⟩
  linarith

theorem upper_semicontinuous (hb : ∀ y, |f y| ≤ B) : UpperSemicontinuous (upper f) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro c
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change upper f x < c at hx
  obtain ⟨b,⟨r,hr,hb'⟩,hbc⟩ := exists_lt_of_csInf_lt ⟨_,boundedLocal hb x⟩ hx
  refine ⟨Metric.ball x r,fun y hy => ?_,Metric.isOpen_ball,Metric.mem_ball_self hr⟩
  have d : dist x y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hy
  exact lt_of_le_of_lt (upper_le ⟨r-dist x y,by linarith,fun z hz =>
    hb' z (by linarith [dist_triangle x y z])⟩) hbc

def mid (f : Y → ℝ) (x : Y) : ℝ := (upper f x - upper (-f) x)/2
def width (f : Y → ℝ) (x : Y) : ℝ := upper f x + upper (-f) x

omit [MetricSpace Y] in
theorem neg_bound (hb : ∀ y, |f y| ≤ B) : ∀ y, |(-f) y| ≤ B := by
  intro y
  simpa using hb y

theorem mid_measurable [MeasurableSpace Y] [BorelSpace Y] (hb : ∀ y, |f y| ≤ B) :
    Measurable (mid f) :=
  ((upper_semicontinuous hb).measurable.sub
    (upper_semicontinuous (neg_bound hb)).measurable).div_const _

theorem mid_bound (hb : ∀ y, |f y| ≤ B) (x : Y) : |mid f x| ≤ B := by
  have h := le_upper (neg_bound hb) x
  rw [Pi.neg_apply] at h
  unfold mid
  apply abs_le.mpr
  constructor <;> linarith [le_upper hb x,abs_le.mp (hb x),upper_le (boundedLocal hb x),
    upper_le (boundedLocal (neg_bound hb) x)]

theorem mid_distance (hb : ∀ y, |f y| ≤ B) (x : Y) : |f x - mid f x| ≤ width f x / 2 := by
  have h := le_upper (neg_bound hb) x
  rw [Pi.neg_apply] at h
  unfold mid width
  apply abs_le.mpr
  constructor <;> linarith [le_upper hb x]

variable {T : Y → Y → Y → Prop}

/-- Two distinct first rays determine the plane. Its other rays need only
converge to the prescribed complements; no Lipschitz constant is required. -/
structure Completion (T : Y → Y → Y → Prop) : Prop where
  swap : ∀ x y n, T x y n → T y x n
  same : ∀ x y z n, T x y n → T x z n → y = z
  nearby : ∀ x y z w n, T x y n → T z w n → x ≠ z → ∀ δ : ℝ, 0 < δ →
    ∃ r : ℝ, 0 < r ∧ ∀ a b, dist x a < r → dist z b < r →
      ∃ c d m, T a c m ∧ T b d m ∧ dist y c < δ ∧ dist w d < δ

def difference (T : Y → Y → Y → Prop) (f : Y → ℝ) (R : ℝ) : Prop :=
  ∀ x y z w n, T x y n → T z w n → |f x + f y - (f z + f w)| ≤ R

theorem oriented (G : Completion T) (hb : ∀ y, |f y| ≤ B)
    (hd : difference T f R) (hr : 0 ≤ R) {x y z w n : Y}
    (i : T x y n) (j : T z w n) (h₁ : width f y ≤ width f x) (h₂ : width f w ≤ width f z) :
    mid f x + mid f y - (mid f z + mid f w) ≤ R := by
  by_cases h : x = z
  · subst z
    rw [G.same _ _ _ _ i j,sub_self]
    exact hr
  apply le_of_forall_pos_le_add
  intro ε hε
  have e : 0 < ε/4 := by positivity
  obtain ⟨s,hs,us⟩ := near_upper (neg_bound hb) (x := y) (lt_add_of_pos_right _ e)
  obtain ⟨t,ht,ut⟩ := near_upper hb (x := w) (lt_add_of_pos_right _ e)
  obtain ⟨r,hr',k⟩ := G.nearby _ _ _ _ _ i j h _ (lt_min hs ht)
  obtain ⟨a,ha,ua⟩ := approach f x hr' e
  obtain ⟨b,hb',ub⟩ := approach (-f) z hr' e
  obtain ⟨c,d,m,l,p,hc,hd'⟩ := k a b ha hb'
  have v := us c (lt_min_iff.mp hc).1
  rw [Pi.neg_apply] at v ub
  unfold width at h₁ h₂
  unfold mid
  linarith [ut d (lt_min_iff.mp hd').2,(abs_le.mp (hd _ _ _ _ _ l p)).2]

theorem mid_difference (G : Completion T) (hb : ∀ y, |f y| ≤ B)
    (hd : difference T f R) (hr : 0 ≤ R) : difference T (mid f) R := by
  have order : ∀ x y z w n, T x y n → T z w n →
      mid f x + mid f y - (mid f z + mid f w) ≤ R := by
    intro x y z w n i j
    rcases le_total (width f y) (width f x) with a|a <;>
      rcases le_total (width f w) (width f z) with b|b
    · exact oriented G hb hd hr i j a b
    · rw [add_comm (mid f z)]
      exact oriented G hb hd hr i (G.swap _ _ _ j) a b
    · rw [add_comm (mid f x)]
      exact oriented G hb hd hr (G.swap _ _ _ i) j a b
    · rw [add_comm (mid f x),add_comm (mid f z)]
      exact oriented G hb hd hr (G.swap _ _ _ i) (G.swap _ _ _ j) a b
  intro x y z w n i j
  exact abs_le.mpr ⟨by linarith [order _ _ _ _ _ j i],order _ _ _ _ _ i j⟩

end EMG.SharedLine
