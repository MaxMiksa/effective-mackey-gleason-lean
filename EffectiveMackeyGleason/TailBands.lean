import EffectiveMackeyGleason.TailOdd

noncomputable section
namespace EMG.Tail
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

/-- A rectangular test on a central summand. The two sign choices
are admissible independently of all other summands. -/
structure Band (S : Spectrum X) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  test : X → Prop
  proj : ∀ p, test p → S.proj p
  T : Reflection S
  F : Reflection S
  entry : X → Y
  flip : ∀ p, test p → test (F.act p)
  neg : ∀ p, test p → entry (F.act p) = -entry p

namespace Band
variable {a b c u v : Band S Y} {r s t : ℝ}

def residual (a : Band S Y) (g : X → ℝ) (L : Y →L[ℝ] ℝ) (p : X) :=
  both g a.T.act a.F.act p-L (a.entry p)

theorem residual_flip (a : Band S Y) (g : X → ℝ) (L : Y →L[ℝ] ℝ)
    {p : X} (hp : a.test p) :
    a.residual g L (a.F.act p) = -a.residual g L p := by
  unfold residual both odd
  rw [a.F.involution,a.neg p hp,map_neg]
  ring

def Lower (a : Band S Y) (g : X → ℝ) (r : ℝ) :=
  ∀ (L : Y →L[ℝ] ℝ) (k : ℝ), (∀ p, a.test p → |a.residual g L p| ≤ k) → r ≤ k

def Upper (a : Band S Y) (g : X → ℝ) (r : ℝ) :=
  ∃ L : Y →L[ℝ] ℝ, ∀ p, a.test p → |a.residual g L p| ≤ r

theorem Lower.one_sided (h : a.Lower g r) (L : Y →L[ℝ] ℝ) (k : ℝ)
    (u : ∀ p, a.test p → a.residual g L p ≤ k) : r ≤ k := by
  apply h L k
  intro p hp
  have z := u _ (a.flip p hp)
  rw [a.residual_flip g L hp] at z
  exact abs_le.mpr ⟨by linarith,u p hp⟩

/-- The joint flips restrict to the individual flips, including after
the first reflection. The entry maps are expressed in a common space. -/
structure Join (a b c : Band S Y) : Prop where
  test : ∀ p q, a.test p → b.test q → c.test (p+q)
  orth : ∀ p q, a.test p → b.test q → S.orth p q
  entry : ∀ p q, a.test p → b.test q → c.entry (p+q) = a.entry p+b.entry q
  leftT : ∀ p, a.test p → c.T.act p = a.T.act p
  leftF : ∀ p, a.test p → c.F.act p = a.F.act p
  rightT : ∀ q, b.test q → c.T.act q = b.T.act q
  rightF : ∀ q, b.test q → c.F.act q = b.F.act q

theorem Join.error (h : Join a b c) (d : Data S g B ε) (L : Y →L[ℝ] ℝ)
    {p q : X} (hp : a.test p) (hq : b.test q) :
    |c.residual g L (p+q)-a.residual g L p-b.residual g L q| ≤ ε := by
  have i := (odd_data (odd_data d c.T) c.F).add _ _ (a.proj p hp) (b.proj q hq) (h.orth p q hp hq)
  change |both g c.T.act c.F.act (p+q)-both g c.T.act c.F.act p-
    both g c.T.act c.F.act q| ≤ ε at i
  have l : both g c.T.act c.F.act p = both g a.T.act a.F.act p := by
    unfold both odd
    rw [h.leftF p hp,h.leftT p hp,h.leftT _ (a.flip p hp)]
  have m : both g c.T.act c.F.act q = both g b.T.act b.F.act q := by
    unfold both odd
    rw [h.rightF q hq,h.rightT q hq,h.rightT _ (b.flip q hq)]
  rw [l,m,abs_le] at i
  unfold residual
  rw [h.entry p q hp hq,map_add,abs_le]
  constructor <;> linarith only [i]

theorem Join.lower (h : Join a b c) (d : Data S g B ε)
    (ha : a.Lower g r) (hb : b.Lower g s) : c.Lower g (r+s-ε) := by
  intro L k fit
  have i (q) (hq : b.test q) : r ≤ k+ε-b.residual g L q := by
    apply ha.one_sided L
    intro p hp
    have j := abs_le.mp (h.error d L hp hq)
    have w := abs_le.mp (fit _ (h.test p q hp hq))
    linarith only [j,w]
  have z := hb.one_sided L (k+ε-r) (fun q hq => by linarith only [i q hq])
  linarith only [z]

theorem two_bands (d : Data S g B ε) (h : Join a b c)
    (ha : a.Lower g r) (hb : b.Lower g s) (fit : c.Upper g (147*ε)) :
    r+s ≤ 148*ε := by
  obtain ⟨L,k⟩ := fit
  linarith only [h.lower d ha hb L _ k]

theorem three_bands (d : Data S g B ε) (h : Join a b u) (j : Join u c v)
    (ha : a.Lower g r) (hb : b.Lower g s) (hc : c.Lower g t)
    (fit : v.Upper g (147*ε)) : r+s+t ≤ 149*ε := by
  obtain ⟨L,k⟩ := fit
  linarith only [j.lower d (h.lower d ha hb) hc L _ k]

end Band
end EMG.Tail
