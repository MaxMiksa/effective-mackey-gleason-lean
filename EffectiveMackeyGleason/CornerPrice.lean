import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Corner oscillation estimates and the binary trace expansion. -/
noncomputable section
namespace EMG.CornerPrice

variable {P : Type*} {ε E A : ℝ}

/-- A bounded family cannot have strictly expanding positive excess. -/
theorem doubling {f : P → ℝ} {B c : ℝ} (bound : ∀ x, f x ≤ B)
    (step : ∀ x, ∃ y, 2 * f x ≤ f y + c) (x : P) : f x ≤ c := by
  have hb : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨y,rfl⟩; exact bound y⟩
  have h : sSup (Set.range f) ≤ (sSup (Set.range f) + c) / 2 := by
    refine csSup_le ⟨f x, x, rfl⟩ ?_
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := step u
    linarith [le_csSup hb (Set.mem_range_self v)]
  linarith [le_csSup hb (Set.mem_range_self x)]

/-- The signed approximation and its positive part. -/
theorem charge {V signed mass : ℝ} (approx : |V - signed| ≤ 29 * (2 * ε))
    (neg : 0 ≤ mass - signed) (small : mass - signed ≤ 29 * (2 * ε)) :
    V ≤ mass + 58 * ε ∧ mass ≤ V + 116 * ε := by
  obtain ⟨l,u⟩ := abs_le.mp approx
  constructor <;> linarith

/-- The comparison data are local. Only the cut splitting the join
needs the full cut price. The other two upper bounds use central cuts.
The predicate on complements permits an untouched small summand. -/
structure Comparison (P : Type*) (ε E A : ℝ) where
  d : P → ℝ
  osc : P → ℝ
  mass : P → ℝ
  unit : P
  other : P → P
  active : P → Prop
  central : P → Prop
  split : P → P → P → Prop
  separated : P → P → P → Prop
  swap : P → P → Prop
  full : central unit
  nonneg : ∀ p, 0 ≤ d p
  cap : ∀ p, mass p ≤ mass unit
  residual : osc unit = 2 * d unit
  trivialFit : ∀ p, 2 * d p ≤ osc p
  disjoint : ∀ p, osc p + osc (other p) ≤ osc unit + 2 * ε
  complement : ∀ p, mass p + mass (other p) = mass unit
  total : osc unit ≤ mass unit + 58 * ε
  corrected : ∀ z, central z → mass z ≤ osc z + 116 * ε
  glue : ∀ z, central z → 2 * d unit ≤ 2 * d z + osc (other z) + 2 * ε
  lower : ∀ x y u, split x y u → d x + d y - ε ≤ d u
  upper : ∀ x y u, split x y u → active x →
    d u ≤ d x + d y + (E + A + 1) * ε
  forget : ∀ x y u, separated x y u → split x y u
  paste : ∀ x y u, separated x y u → d u ≤ d x + d y + ε
  transport : ∀ x y, swap x y → d y ≤ d x + 2 * E * ε
  compare : ∀ p, active p → ∃ q b u c z t r,
    swap p q ∧ split p b u ∧ split c b q ∧ central z ∧
    separated z t u ∧ separated t c r ∧ active r ∧ mass r = 2 * mass p - mass z

variable (D : Comparison P ε E A)

theorem mass_bound : D.mass D.unit ≤ 2 * D.d D.unit + 116 * ε := by
  rw [← D.residual]
  exact D.corrected _ D.full

theorem central_lower (z : P) (hz : D.central z) :
    D.mass z / 2 - (2 * 29 + 2) * ε ≤ D.d z := by
  linarith [D.corrected z hz, D.glue z hz, D.disjoint z, D.residual]

theorem deficit_step (p : P) (hp : D.active p) :
    ∃ r, D.active r ∧ 2 * (D.mass p / 2 - D.d p) ≤
      D.mass r / 2 - D.d r + (E + A + 2 * E + 2 * 29 + 6) * ε := by
  obtain ⟨q,b,u,c,z,t,r,s,h₁,h₂,hz,h₃,h₄,hr,m⟩ := D.compare p hp
  refine ⟨r,hr,?_⟩
  linarith only [D.upper p b u h₁ hp, D.lower c b q h₂, D.transport p q s,
    D.lower z t u (D.forget _ _ _ h₃), D.paste t c r h₄, central_lower D z hz, m]

theorem distance_lower (p : P) (hp : D.active p) :
    D.mass p / 2 - D.d p ≤ (E + A + 2 * E + 2 * 29 + 6) * ε := by
  refine doubling (f := fun x : {x // D.active x} => D.mass x / 2 - D.d x)
    (B := D.mass D.unit / 2) ?_ ?_ ⟨p,hp⟩
  · intro x
    linarith [D.cap x, D.nonneg x]
  · intro x
    obtain ⟨r,hr,h⟩ := deficit_step D x x.property
    exact ⟨⟨r,hr⟩,h⟩

theorem oscillation (p : P) (hp : D.active (D.other p)) :
    D.osc p ≤ D.mass p + (2 * (E + A) + 4 * E + 6 * 29 + 14) * ε := by
  linarith only [D.disjoint p, D.total, D.complement p, D.trivialFit (D.other p),
    distance_lower D (D.other p) hp]

/-- Cancel the shared intersection before applying oscillation, not after. -/
theorem cancel {g b i x y v : ℝ} (p : P) (hp : D.active (D.other p))
    (left : |g - i - x| ≤ ε) (right : |b - i - y| ≤ ε)
    (center : |b - v| ≤ 29 * ε) (rangeBound : |x - y| ≤ D.osc p) :
    |g - v| ≤ D.mass p + (2 * (E + A) + 4 * E + 7 * 29 + 16) * ε := by
  obtain ⟨l₁,u₁⟩ := abs_le.mp left
  obtain ⟨l₂,u₂⟩ := abs_le.mp right
  obtain ⟨l₃,u₃⟩ := abs_le.mp center
  obtain ⟨l₄,u₄⟩ := abs_le.mp (rangeBound.trans (oscillation D p hp))
  apply abs_le.mpr
  constructor <;> linarith

def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n * (1 / 2)

theorem weights : HasSum weight 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
    (by norm_num)).mul_right (1 / 2)
  norm_num at h
  exact h

theorem average {a b g c : ℝ} {v m : ℕ → ℝ}
    (hv : HasSum (fun n => weight n * v n) a)
    (hm : HasSum (fun n => weight n * m n) b)
    (point : ∀ n, |g - v n| ≤ m n + c) : |g - a| ≤ b + c := by
  have left := ((weights.mul_right g).sub hv).tendsto_sum_nat.abs
  have right := (hm.add (weights.mul_right c)).tendsto_sum_nat
  rw [one_mul] at left right
  refine le_of_tendsto_of_tendsto left right (Filter.Eventually.of_forall fun N => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hn : 0 ≤ weight n := by unfold weight; positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hn, ← mul_add]
  exact mul_le_mul_of_nonneg_left (point n) hn

variable {Z : Type*} [NormedCommRing Z] [NormedAlgebra ℝ Z]
  (L ν : Z →L[ℝ] ℝ) {r : Z} {β : ℕ → Z}

/-- The symmetric difference has affine trace in the binary digit. -/
theorem binary_mass (digits : HasSum (fun n => weight n • β n) r) :
    HasSum (fun n => weight n * L (r + β n - (2 * r) * β n))
      (2 * L (r * (1 - r))) := by
  have h := L.hasSum (((weights.smul_const r).add digits).sub (digits.mul_left (2 * r)))
  rw [one_smul, show r + r - 2 * r * r = (2 : ℝ) • (r * (1 - r)) by
    rw [two_smul]; ring, map_smul, smul_eq_mul] at h
  simpa only [mul_smul_comm, ← smul_add, ← smul_sub, map_smul, smul_eq_mul] using h

/-- Data for one central digit. The same two functionals are used for every digit. -/
def Digit (C : Comparison P ε E A) (L ν : Z →L[ℝ] ℝ) (g : ℝ) (r b : Z) : Prop :=
  ∃ (p : P) (i x y u : ℝ), C.active (C.other p) ∧
    C.mass p = L (r + b - (2 * r) * b) ∧ |g - i - x| ≤ ε ∧
    |u - i - y| ≤ ε ∧ |u - ν b| ≤ 29 * ε ∧ |x - y| ≤ C.osc p

theorem binary_bound {g : ℝ} (digits : HasSum (fun n => weight n • β n) r)
    (h : ∀ n, Digit D L ν g r (β n)) :
    |g - ν r| ≤ 2 * L (r * (1 - r)) + (2 * (E + A) + 4 * E + 7 * 29 + 16) * ε := by
  have hv : HasSum (fun n => weight n * ν (β n)) (ν r) := by
    simpa only [map_smul, smul_eq_mul] using ν.hasSum digits
  refine average hv (binary_mass L digits) (fun n => ?_)
  obtain ⟨p,i,x,y,u,hp,m,a,b,c,d⟩ := h n
  rw [← m]
  exact cancel D p hp a b c d

theorem terminal (C : Comparison P ε 1720 580) {g : ℝ}
    (digits : HasSum (fun n => weight n • β n) r)
    (h : ∀ n, Digit C L ν g r (β n)) :
    |g - ν r| ≤ 2 * L (r * (1 - r)) + 11699 * ε := by
  have t := binary_bound C L ν digits h
  norm_num at t
  exact t

end EMG.CornerPrice
