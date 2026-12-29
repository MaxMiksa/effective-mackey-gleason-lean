import EffectiveMackeyGleason.FiveAxes

noncomputable section
namespace EMG.FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

theorem orbit_bound (d : Data S g B ε) {p : Orbit X} (h : ∀ i, S.proj (p i)) :
    |mean g p| ≤ B := by
  have a := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => d.bound _ (h i)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  unfold mean
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)]
  push_cast at a
  linarith

/-- The two digits are complementary on the second coordinate. -/
structure Path (S : Spectrum X) (p : Orbit X) where
  axes : ℕ → Axes X
  proj : ∀ n i, S.proj ((axes n).1 i) ∧ S.proj ((axes n).2 i)
  first : X
  second : X
  snd_proj : S.proj second
  other : Orbit X
  start : Restore S p other (axes 0) (fixed first,fixed second)
  bit : ℕ → X
  step : ∀ n, ∃ l r s, Digit S (axes n) (axes (n+1)) (fixed l,fixed r) ∧
    S.proj l ∧ S.proj r ∧ S.proj s ∧ S.orth r s ∧ r+s = second ∧
    S.orth l s ∧ l+s = bit n

variable {p : Orbit X}

def score (g : X → ℝ) (a : Path S p) (n : ℕ) := diff g (a.axes n) + g a.second

theorem start (d : Data S g B ε) (a : Path S p) :
    |mean g p - score g a 0| ≤ 9*ε := by
  have h := restore d a.start
  simp only [fixed_mean,abs_le] at h
  unfold score
  rw [abs_le]
  constructor <;> linarith

theorem score_bound (d : Data S g B ε) (a : Path S p) (n : ℕ) :
    |score g a n| ≤ 3*B := by
  have u := abs_le.mp (orbit_bound d (p:=(a.axes n).1) (fun i => (a.proj n i).1))
  have v := abs_le.mp (orbit_bound d (p:=(a.axes n).2) (fun i => (a.proj n i).2))
  have w := abs_le.mp (d.bound _ a.snd_proj)
  unfold score diff
  rw [abs_le]
  constructor <;> linarith

theorem score_step (d : Data S g B ε) (a : Path S p) (n : ℕ) :
    |2*score g a n-score g a (n+1)-g (a.bit n)| ≤ 58*ε := by
  obtain ⟨l,r,s,t,hl,hr,hs,o,e,u,v⟩ := a.step n
  have k := digit d t
  simp only [diff,fixed_mean,abs_le] at k
  have i := d.add _ _ hr hs o
  have j := d.add _ _ hl hs u
  unfold defect at i j
  rw [e,abs_le] at i
  rw [v,abs_le] at j
  unfold score diff
  rw [abs_le]
  constructor <;> linarith only [i,j,k]

theorem telescope (w : ℕ → ℝ) {b : ℝ} (h : ∀ n, |w n| ≤ b) :
    HasSum (fun n => weight n * (2*w n-w (n+1))) (w 0) := by
  have t : Summable (fun n => weight n * w n) := by
    apply Summable.of_norm_bounded _ (weight_sum.mul_right b).summable
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg n)]
    exact mul_le_mul_of_nonneg_left (h n) (weight_nonneg n)
  have a := t.hasSum
  have c := (hasSum_nat_add_iff' 1).mpr a
  convert (a.mul_left 2).sub (c.mul_left 2) using 1
  · funext n
    simp only [weight,pow_succ]
    ring
  · rw [Finset.sum_range_one]
    unfold weight
    ring

/-- A single sign orbit consists of the two reflections in equal numbers. -/
def Reflections (a : Orbit X) (p q : X) :=
  ∃ σ : Equiv.Perm (Fin 32), ∀ i, (a i = p ∧ a (σ i) = q) ∨ (a i = q ∧ a (σ i) = p)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem reflection (g : X → ℝ) {a : Orbit X} {p q : X} (h : Reflections a p q) :
    mean g a = (g p+g q)/2 := by
  obtain ⟨σ,h⟩ := h
  have e (i) : g (a i)+g (a (σ i)) = g p+g q := by
    rcases h i with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r]
    ring
  have t := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => e i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp σ (fun i => g (a i)),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  push_cast at t
  unfold mean
  linarith

/-- The commuting summand is stationary. Spectral expansion is required
only for the diagonal element, never for the original scalar function. -/
structure Blocks (S : Spectrum X) (p q x : X) (side : X → Prop) where
  left : Orbit X
  right : Orbit X
  a : Path S left
  b : Path S right
  common : X
  hc : S.proj common
  join : ∃ u v, Pair S left right u ∧ Pair S u (fixed common) v ∧ Reflections v p q
  bits : ℕ → X
  merge : ∀ n, ∃ u, Pair S (fixed (a.bit n)) (fixed (b.bit n)) u ∧
    Pair S u (fixed common) (fixed (bits n))
  support : ∀ n, side (bits n)
  expansion : HasSum (fun n => weight n • bits n) x

theorem even (d : Data S g B ε) {p q x : X} {side : X → Prop} (c : Blocks S p q x side)
    {L : X →L[ℝ] ℝ} {D : ℝ} (fit : ∀ y, side y → |g y-L y| ≤ D) :
    |(g p+g q)/2-L x| ≤ 138*ε+D := by
  let w := fun n => score g c.a n + score g c.b n + g c.common
  have init : |(g p+g q)/2-w 0| ≤ 20*ε := by
    obtain ⟨u,v,h,k,r⟩ := c.join
    have i := abs_le.mp (pair d h)
    have j := abs_le.mp (pair d k)
    rw [fixed_mean,reflection g r] at j
    have l := abs_le.mp (start d c.a)
    have m := abs_le.mp (start d c.b)
    unfold w
    rw [abs_le]
    constructor <;> linarith only [i,j,l,m]
  have bound (n) : |w n| ≤ 7*B := by
    have i := abs_le.mp (score_bound d c.a n)
    have j := abs_le.mp (score_bound d c.b n)
    have k := abs_le.mp (d.bound _ c.hc)
    unfold w
    rw [abs_le]
    constructor <;> linarith
  have step (n) : |2*w n-w (n+1)-L (c.bits n)| ≤ 118*ε+D := by
    obtain ⟨u,h,k⟩ := c.merge n
    have i := abs_le.mp (pair d h)
    have j := abs_le.mp (pair d k)
    simp only [fixed_mean] at i j
    have l := abs_le.mp (score_step d c.a n)
    have m := abs_le.mp (score_step d c.b n)
    have r := abs_le.mp (fit _ (c.support n))
    unfold w
    rw [abs_le]
    constructor <;> linarith only [i,j,l,m,r]
  have t := (telescope w bound).sub (c.expansion.map L L.continuous)
  have v := t.norm_le_of_bounded (weight_sum.mul_right (118*ε+D)) (by
    intro n
    simp only [Function.comp_apply,map_smul,smul_eq_mul,← mul_sub,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (weight_nonneg n)]
    exact mul_le_mul_of_nonneg_left (step n) (weight_nonneg n))
  rw [Real.norm_eq_abs,one_mul] at v
  calc
    _ ≤ _ := abs_sub_le _ (w 0) _
    _ ≤ 20*ε+(118*ε+D) := add_le_add init v
    _ = _ := by ring

end EMG.FiveAxes
