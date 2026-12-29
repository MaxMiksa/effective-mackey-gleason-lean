import EffectiveMackeyGleason.RealizeCorners
import EffectiveMackeyGleason.CornerPriceCut

noncomputable section
namespace EMG.Realize
open Compression CornerPrice
open scoped Matrix.L2OpNorm

variable {n : ℕ} {ε E A : ℝ} {μ : Space n → ℝ}

def Inside (p : Point n) (x : Space n) :=
  x.IsHermitian ∧ x*x=x ∧ p.val*x=x

theorem inside_zero (p : Point n) : Inside p 0 := by simp [Inside, Matrix.IsHermitian]
theorem inside_self (p : Point n) : Inside p p.val :=
  ⟨p.property.1,p.property.2,p.property.2⟩

theorem inside_right {p : Point n} {x : Space n} (h : Inside p x) : x*p.val=x := by
  simpa only [Matrix.conjTranspose_mul,h.1.eq,p.property.1.eq]
    using congrArg Matrix.conjTranspose h.2.2

def Additive (μ : Space n → ℝ) (ε : ℝ) :=
  ∀ p q : Point n, p.val*q.val = 0 → |μ (p.val+q.val)-μ p.val-μ q.val| ≤ ε

theorem join_inside (add : Additive μ ε) {p q r : Point n} (s : Split p q r) :
    Join (Inside p) (Inside q) (Inside r) μ ε := by
  intro x hx y hy
  let a : Point n := ⟨x,hx.1,hx.2.1⟩
  let b : Point n := ⟨y,hy.1,hy.2.1⟩
  have py : p.val*y=0 := by rw [← hy.2.2,← Matrix.mul_assoc,s.1,zero_mul]
  have qx : q.val*x=0 := by rw [← hx.2.2,← Matrix.mul_assoc,orth_rev s.1,zero_mul]
  have e : a.val*b.val = 0 := by
    change x*y=0
    rw [← inside_right hx,Matrix.mul_assoc,py,mul_zero]
  refine ⟨⟨hx.1.add hy.1,(combine a b e).property.2,?_⟩,add a b e⟩
  rw [← s.2,add_mul,mul_add,mul_add,py,qx,hx.2.2,hy.2.2,add_zero,zero_add]

/-- Local linear approximations on the two sides of a cut and on equal-rank exchanges. -/
structure LocalFits (μ : Space n → ℝ) (ε E A : ℝ) where
  d : Point n → ℝ
  best : ∀ p, Best (Inside p) μ (d p)
  centered : Spread (Inside (full n)) μ 0 (d (full n))
  add : Additive μ ε
  cut : ∀ p q r, Split p q r → CornerPrice.Cut (Inside p) (Inside q) (Inside r) μ ε E A
  exchange : ∀ p q : Point n, q.val.rank = p.val.rank → Commute p.val q.val →
    ∃ (J : Space n →L[ℝ] Space n) (L : Space n →L[ℝ] ℝ),
      (∀ x, Inside q x → Inside p (J x)) ∧
      ∀ x, Inside q x → |(μ x - μ (J x))/2 - L x| ≤ E*ε

variable (F : LocalFits μ ε E A)

theorem nonnegative (p : Point n) : 0 ≤ F.d p := by
  linarith only [(F.best p).hit 0 (inside_zero _) 0 (inside_zero _)]

theorem spread_inside (p : Point n) : Spread (Inside p) μ 0 (F.d (full n)) := by
  intro x hx y hy
  exact F.centered x ⟨hx.1,hx.2.1,one_mul _⟩ y ⟨hy.1,hy.2.1,one_mul _⟩

def width (p : Point n) : ℝ :=
  (width_exists (inside_zero p) (spread_inside F p)).choose

theorem width_spec (p : Point n) : Width (Inside p) μ 0 (width F p) :=
  (width_exists (inside_zero p) (spread_inside F p)).choose_spec

theorem width_min (p : Point n) : 2*F.d p ≤ width F p := by
  have h : Spread (Inside p) μ 0 (width F p / 2) := by
    intro x hx y hy
    linarith only [(width_spec F p).bound x hx y hy]
  linarith only [(F.best p).least _ _ h]

theorem width_full : width F (full n) = 2*F.d (full n) :=
  le_antisymm ((width_spec F _).least _ F.centered) (width_min F _)

theorem width_empty : width F (emptyPoint n) = 0 := by
  apply le_antisymm
  · apply (width_spec F _).least
    intro x hx y hy
    have a : 0 = x := (zero_mul x).symm.trans hx.2.2
    have b : 0 = y := (zero_mul y).symm.trans hy.2.2
    rw [← a,← b,sub_self]
  · linarith only [width_min F (emptyPoint n),nonnegative F (emptyPoint n)]

def fee : ℝ →L[ℝ] ℝ := (2*F.d (full n)) • ContinuousLinearMap.id ℝ ℝ

theorem fee_pos (x : ℝ) (h : 0 ≤ x) : 0 ≤ fee F x :=
  mul_nonneg (mul_nonneg (by norm_num) (nonnegative F _)) h

theorem mean_full [NeZero n] : matrixMean (full n).val = 1 := by
  simp [full,matrixMean,NeZero.ne n]

theorem mean_empty : matrixMean (emptyPoint n).val = 0 := by simp [emptyPoint,matrixMean]

def TrivialSplit (p q r : Point n) :=
  p = emptyPoint n ∧ q = r ∨ q = emptyPoint n ∧ p = r

def comparison [NeZero n] (he : 0 ≤ ε) : Comparison (Point n) ε E A where
  d := F.d
  osc := width F
  mass p := fee F (matrixMean p.val)
  unit := full n
  other := other
  active _ := True
  central p := p = emptyPoint n ∨ p = full n
  split := Split
  separated := TrivialSplit
  swap p q := q.val.rank = p.val.rank ∧ Commute p.val q.val
  full := Or.inr rfl
  nonneg := nonnegative F
  cap p := by
    rw [mean_full]
    exact sub_nonneg.mp (by rw [← map_sub]; exact fee_pos F _ (sub_nonneg.mpr
      (matrixMean_range p.property.1 p.property.2).2))
  residual := width_full F
  trivialFit := width_min F
  disjoint p := osc_lower (join_inside F.add (split_other p)) (width_spec F _)
    (width_spec F _) (width_spec F _)
  complement p := by rw [← map_add, ← split_mass (split_other p)]
  total := by simp [mean_full,width_full,fee,he]
  corrected p hp := by
    rcases hp with rfl|rfl
    · rw [mean_empty,map_zero,width_empty]; linarith
    · simp [mean_full,width_full,fee,he]
  glue p hp := by
    rcases hp with rfl|rfl
    · have e : other (emptyPoint n) = full n := Subtype.ext (sub_zero _)
      rw [e,width_full]
      linarith [nonnegative F (emptyPoint n)]
    · have e : other (full n) = emptyPoint n := Subtype.ext (sub_self _)
      rw [e,width_empty]; linarith
  lower _ _ _ s := split_lower (join_inside F.add s) (F.best _) (F.best _) (F.best _)
  upper p q r s _ := split_upper (F.cut p q r s) (F.best _) (F.best _) (F.best _)
  forget := by
    rintro p q r (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact split_left _
    · exact split_right _
  paste := by
    rintro p q r (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> linarith [nonnegative F (emptyPoint n)]
  transport := by
    intro p q h
    obtain ⟨J,L,a,b⟩ := F.exchange p q h.1 h.2
    exact CornerPrice.swap (F.best _) (F.best _) J L a b
  compare := by
    intro p _
    obtain ⟨q,b,u,c,z,t,r,k,l,s,v,w,a,h,m⟩ := comparison_pattern p
    refine ⟨q,b,u,c,z,t,r,⟨k,l⟩,s,v,w,a,h,trivial,?_⟩
    rw [m,map_sub,two_mul,map_add,two_mul]

end EMG.Realize
