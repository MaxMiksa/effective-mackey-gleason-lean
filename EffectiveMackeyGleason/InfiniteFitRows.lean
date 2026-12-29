import EffectiveMackeyGleason.ConvexRowsFit

noncomputable section
namespace EMG.InfiniteFit
open ConvexRows SharpCapacity
universe u v
variable {X : Type u} {Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

structure Reflection (S : Spectrum X) where
  act : X →ₗ[ℝ] X
  proj : ∀ p, S.proj p → S.proj (act p)
  orth : ∀ p q, S.proj p → S.proj q → S.orth p q → S.orth (act p) (act q)
  twice : ∀ p, act (act p) = p

def odd (a : Reflection S) (g : X → ℝ) (p : X) := (g p - g (a.act p))/2

theorem odd_data (d : Data S g B ε) (a : Reflection S) : Data S (odd a g) B ε := by
  refine ⟨d.bound_nonneg,d.error_nonneg,by simp [odd],?_,?_⟩
  · intro p hp
    have l := abs_le.mp (d.bound p hp)
    have r := abs_le.mp (d.bound _ (a.proj _ hp))
    unfold odd
    rw [abs_le]
    constructor <;> linarith
  · intro p q hp hq o
    have l := abs_le.mp (d.add p q hp hq o)
    have r := abs_le.mp (d.add _ _ (a.proj _ hp) (a.proj _ hq) (a.orth p q hp hq o))
    unfold defect at l r ⊢
    unfold odd
    rw [map_add,abs_le]
    constructor <;> linarith

structure Rectangle (S : Spectrum X) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  left : Reflection S
  right : Reflection S
  commute : ∀ p, left.act (right.act p) = right.act (left.act p)
  space : Submodule ℝ X
  retract : Retract space Z
  entry : X →L[ℝ] space

variable {R : Rectangle S Z}

def value (R : Rectangle S Z) (g : X → ℝ) := odd R.right (odd R.left g)

theorem value_data (R : Rectangle S Z) (d : Data S g B ε) :
    Data S (value R g) B ε := odd_data (odd_data d _) _

/-- Admissibility is expressed entirely in terms of the projections,
the two symmetries and the column coordinates. -/
structure Window (R : Rectangle S Z) where
  chart : Chart S R.space
  null : ∀ p, S.proj p → chart.null p → R.left.act p = p ∨ R.right.act p = p
  flip : chart.flip = R.right.act

def Sees (W : Window R) (p : X) := Recovery W.chart p (R.entry p)

theorem window_values (d : Data S g B ε) (W : Window R) :
    Values W.chart (value R g) B ε := by
  refine ⟨value_data R d,?_,?_⟩
  · intro p hp hn
    unfold value odd
    rcases W.null p hp hn with h | h
    · rw [R.commute,h];ring
    · rw [h];ring
  · intro p _
    unfold value odd
    rw [W.flip,R.right.twice]
    ring

theorem window_fit (graphs : Expanders) (transport : Transport Z) (d : Data S g B ε)
    (W : Window R) :
    ∃ L : R.space →L[ℝ] ℝ, ∀ p, Sees W p → |value R g p - L (R.entry p)| ≤ 215*ε := by
  obtain ⟨L,h⟩ := ConvexRows.rectangle graphs transport R.retract (window_values d W)
  exact ⟨L,fun p hp => h p _ hp⟩

/-- Core projections realize all entries without using a tail. Each summand
of a reducing split is visible in some window containing this core. -/
structure Column (R : Rectangle S Z) where
  core : X → Prop
  base : Window R
  visible : ∀ p, core p → Sees base p
  realize : ∀ p, S.proj p → ∃ q, core q ∧ R.entry q = R.entry p
  split : ∀ p, S.proj p → ∃ a b, S.proj a ∧ S.proj b ∧ S.orth a b ∧ p = a+b ∧
    (∃ W : Window R, Sees W a ∧ ∀ q, core q → Sees W q) ∧
    (∃ W : Window R, Sees W b ∧ ∀ q, core q → Sees W q)

theorem column_fit (graphs : Expanders) (transport : Transport Z) (d : Data S g B ε)
    (c : Column R) :
    ∃ L : X →L[ℝ] ℝ, Fits S (value R g) L (1291*ε) := by
  obtain ⟨L,hL⟩ := window_fit graphs transport d c.base
  have local_fit (p) (hp : S.proj p)
      (w : ∃ W : Window R, Sees W p ∧ ∀ q, c.core q → Sees W q) :
      |value R g p-L (R.entry p)| ≤ 645*ε := by
    obtain ⟨W,v,h⟩ := w
    obtain ⟨M,hM⟩ := window_fit graphs transport d W
    obtain ⟨q,hq,e⟩ := c.realize p hp
    have i := abs_le.mp (hL q (c.visible q hq))
    have j := abs_le.mp (hM q (h q hq))
    have k := abs_le.mp (hM p v)
    rw [e] at i j
    rw [abs_le]
    constructor <;> linarith only [i,j,k]
  refine ⟨L.comp R.entry,fun p hp => ?_⟩
  obtain ⟨a,b,ha,hb,o,rfl,u,v⟩ := c.split p hp
  have i := abs_le.mp (local_fit a ha u)
  have j := abs_le.mp (local_fit b hb v)
  have k := abs_le.mp ((value_data R d).add _ _ ha hb o)
  unfold defect at k
  rw [ContinuousLinearMap.comp_apply,map_add,map_add,abs_le]
  constructor <;> linarith only [i,j,k]

structure TwoColumns (e : Reflection S) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  a : Rectangle S Z
  b : Rectangle S Z
  first : Column a
  second : Column b
  sourceA : a.left = e
  sourceB : b.left = e
  product : ∀ p, e.act (a.right.act p) = b.right.act p

theorem two_columns (graphs : Expanders) (transport : Transport Z) (d : Data S g B ε)
    {e : Reflection S} (c : TwoColumns e Z) :
    ∃ L : X →L[ℝ] ℝ, Fits S (odd e g) L (2582*ε) := by
  obtain ⟨L,hL⟩ := column_fit graphs transport d c.first
  obtain ⟨M,hM⟩ := column_fit graphs transport d c.second
  refine ⟨L+M,fun p hp => ?_⟩
  have eq : odd e g p = value c.a g p + value c.b g p := by
    unfold value odd
    rw [c.sourceA,c.sourceB,← c.product,e.twice]
    ring
  rw [eq,ContinuousLinearMap.add_apply,abs_le]
  have i := abs_le.mp (hL p hp)
  have j := abs_le.mp (hM p hp)
  constructor <;> linarith only [i,j]

end EMG.InfiniteFit
