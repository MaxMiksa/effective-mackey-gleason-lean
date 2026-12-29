import EffectiveMackeyGleason.CornerPriceCut

/-! Derivation of the binary comparison data from geometric cut witnesses.
The trace is tested against one positive central functional. -/
noncomputable section
namespace EMG.CornerPrice

variable {X P Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedCommRing Z] [NormedAlgebra ℝ Z]
  {μ : X → ℝ} {L : Z →L[ℝ] ℝ} {ε E A : ℝ}

/-- Positive part of a signed charge, in the least upper bound formulation.
The lower witnesses range over the two pieces of each central split. -/
def PositivePart (central : P → Prop) (split : P → P → P → Prop)
    (signed mass : P → ℝ) :=
  ∀ z, central z → signed z ≤ mass z ∧
    ∀ b, (∀ x y, central x → central y → split x y z → signed x ≤ b) → mass z ≤ b

/-- No estimates on corner distances are assumed. The data include
the scalar charge approximation, its positive extension, the optimal
centering on the whole block and the geometric comparison pattern. -/
structure Model (P : Type*) (μ : X → ℝ) (L : Z →L[ℝ] ℝ) (ε E A : ℝ) where
  proj : P → X → Prop
  zero : ∀ p, proj p 0
  unit : P
  other : P → P
  active : P → Prop
  central : P → Prop
  split : P → P → P → Prop
  separated : P → P → P → Prop
  swap : P → P → Prop
  d : P → ℝ
  osc : P → ℝ
  trace : P → Z
  signed : P → ℝ
  full : central unit
  best : ∀ p, Best (proj p) μ (d p)
  centered : Spread (proj unit) μ 0 (d unit)
  width : ∀ p, Width (proj p) μ 0 (osc p)
  positive : ∀ p, 0 ≤ L (trace p)
  normal : trace unit = 1
  additive : ∀ x y z, split x y z → trace z = trace x + trace y
  conjugate : ∀ x y, swap x y → trace y = trace x
  addCharge : ∀ x y z, central x → central y → split x y z → signed z = signed x + signed y
  approx : ∀ z, central z → |osc z - signed z| ≤ 29 * (2 * ε)
  envelope : PositivePart central split signed (fun p => L (trace p))
  complement : ∀ p, split p (other p) unit
  centralSplit : ∀ z, central z → separated z (other z) unit
  forget : ∀ x y z, separated x y z → split x y z
  join : ∀ x y z, split x y z → Join (proj x) (proj y) (proj z) μ ε
  pieces : ∀ x y z, separated x y z → Pieces (proj x) (proj y) (proj z) μ ε
  cut : ∀ x y z, split x y z → active x → Cut (proj x) (proj y) (proj z) μ ε E A
  reflect : ∀ x y, swap x y → ∃ (J : X →L[ℝ] X) (φ : X →L[ℝ] ℝ),
    (∀ v, proj y v → proj x (J v)) ∧
    ∀ v, proj y v → |(μ v - μ (J v)) / 2 - φ v| ≤ E * ε
  compare : ∀ p, active p → ∃ q b u c z t r,
    swap p q ∧ split p b u ∧ split c b q ∧ central z ∧
    separated z t u ∧ separated t c r ∧ active r

namespace Model
variable (M : Model P μ L ε E A)

theorem trivial (p : P) : 2 * M.d p ≤ M.osc p := by
  have h : Spread (M.proj p) μ 0 (M.osc p / 2) := by
    intro x hx y hy
    linarith [(M.width p).bound x hx y hy]
  linarith [(M.best p).least _ _ h]

theorem residual : M.osc M.unit = 2 * M.d M.unit :=
  le_antisymm ((M.width _).least _ M.centered) (M.trivial _)

theorem nonnegative (p : P) : 0 ≤ M.d p := by
  linarith [(M.best p).hit 0 (M.zero p) 0 (M.zero p)]

theorem central_charge (z : P) (hz : M.central z) :
    M.osc z ≤ L (M.trace z) + 58 * ε ∧ L (M.trace z) ≤ M.osc z + 116 * ε := by
  obtain ⟨a,b⟩ := M.envelope z hz
  apply charge (M.approx z hz) (sub_nonneg.mpr a)
  apply sub_le_iff_le_add.mpr
  apply b
  intro x y hx hy h
  have e := (abs_le.mp (M.approx y hy)).2
  linarith [M.addCharge x y z hx hy h, M.trivial y, M.nonnegative y]

theorem mass_complement (p : P) :
    L (M.trace p) + L (M.trace (M.other p)) = L (M.trace M.unit) := by
  rw [← map_add,← M.additive _ _ _ (M.complement p)]

theorem binary_trace {p q b u c z t r : P} (s : M.swap p q)
    (a : M.split p b u) (v : M.split c b q)
    (l : M.separated z t u) (k : M.separated t c r) :
    M.trace r = 2 * M.trace p - M.trace z := by
  have h₁ := M.additive _ _ _ a
  have h₂ := M.additive _ _ _ v
  have h₃ := M.additive _ _ _ (M.forget _ _ _ l)
  rw [M.additive _ _ _ (M.forget _ _ _ k),two_mul]
  calc
    _ = (M.trace z + M.trace t) + (M.trace c + M.trace b) - M.trace b - M.trace z := by abel
    _ = _ := by rw [← h₃,h₁,← h₂,M.conjugate _ _ s]; abel

def comparison : Comparison P ε E A where
  d := M.d
  osc := M.osc
  mass p := L (M.trace p)
  unit := M.unit
  other := M.other
  active := M.active
  central := M.central
  split := M.split
  separated := M.separated
  swap := M.swap
  full := M.full
  nonneg := M.nonnegative
  cap p := by linarith [M.mass_complement p,M.positive (M.other p)]
  residual := M.residual
  trivialFit := M.trivial
  disjoint p := osc_lower (M.join _ _ _ (M.complement p)) (M.width _) (M.width _) (M.width _)
  complement := M.mass_complement
  total := (M.central_charge _ M.full).1
  corrected z hz := (M.central_charge z hz).2
  glue z hz := CornerPrice.glue (M.pieces _ _ _ (M.centralSplit z hz))
    (M.best _) (M.width _) (M.best _)
  lower x y u h := split_lower (M.join x y u h) (M.best x) (M.best y) (M.best u)
  upper x y u h a := split_upper (M.cut x y u h a) (M.best x) (M.best y) (M.best u)
  forget := M.forget
  paste x y u h := CornerPrice.paste (M.pieces x y u h) (M.best x) (M.best y) (M.best u)
  transport := by
    intro x y h
    obtain ⟨J,φ,k,t⟩ := M.reflect x y h
    exact CornerPrice.swap (M.best x) (M.best y) J φ k t
  compare := by
    intro p hp
    obtain ⟨q,b,u,c,z,t,r,s,h,v,hz,l,k,hr⟩ := M.compare p hp
    refine ⟨q,b,u,c,z,t,r,s,h,v,hz,l,k,hr,?_⟩
    rw [M.binary_trace s h v l k,two_mul,map_sub,map_add,two_mul]

theorem total : L 1 ≤ 2 * M.d M.unit + 116 * ε := by
  rw [← M.normal]
  exact mass_bound M.comparison

/-- A common intersection and two disjoint differences. The latter
both lie in the symmetric difference corner. -/
structure Difference (M : Model P μ L ε E A) (p b : P) where
  common : P
  left : P
  right : P
  diff : P
  a : M.split common left p
  c : M.split common right b
  union : M.split left right diff
  active : M.active (M.other diff)
  product : M.trace common = M.trace p * M.trace b

variable {p b : P}

theorem difference_trace (D : Difference M p b) :
    M.trace D.diff = M.trace p + M.trace b - 2 * M.trace p * M.trace b := by
  have l := M.additive _ _ _ D.a
  have r := M.additive _ _ _ D.c
  rw [M.additive _ _ _ D.union,mul_assoc,← D.product,two_mul]
  rw [l,r]
  abel

theorem digit (D : Difference M p b) (ν : Z →L[ℝ] ℝ) {x y i : X}
    (hi : M.proj D.common i) (hx : M.proj D.left x) (hy : M.proj D.right y)
    (hν : |μ (i + y) - ν (M.trace b)| ≤ 29 * ε) :
    Digit M.comparison L ν (μ (i + x)) (M.trace p) (M.trace b) := by
  have left := M.join _ _ _ D.a i hi x hx
  have right := M.join _ _ _ D.c i hi y hy
  have u := (M.join _ _ _ D.union x hx 0 (M.zero _)).1
  have v := (M.join _ _ _ D.union 0 (M.zero _) y hy).1
  rw [add_zero] at u
  rw [zero_add] at v
  refine ⟨D.diff,μ i,μ x,μ y,μ (i + y),D.active,congrArg L (M.difference_trace D),
    left.2,right.2,hν,?_⟩
  have a := (M.width _).bound x u y v
  have c := (M.width _).bound y v x u
  simp only [ContinuousLinearMap.zero_apply,sub_zero] at a c
  change |μ x - μ y| ≤ M.osc D.diff
  exact abs_le.mpr ⟨by linarith,a⟩

end Model
end EMG.CornerPrice
