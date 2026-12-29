import EffectiveMackeyGleason.InfiniteFitRows
import EffectiveMackeyGleason.FiveAxesEven
import EffectiveMackeyGleason.SharpAssembly

noncomputable section
namespace EMG.InfiniteFit
open SharpCapacity
universe u v
variable {X : Type u} {Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

/-- The two spectral reflections of a swap coincide on the source corner. -/
structure Copies (S : Spectrum X) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (corner : X → Prop) (n : ℕ) where
  row : Fin n → Rectangle S Z
  window : ∀ j, Window (row j)
  visible : ∀ j p, corner p → Sees (window j) p
  same : ∀ j p, corner p → (row j).left.act p = (row j).right.act p
  disjoint : ∀ p, corner p → ∀ j (t : Finset (Fin n)), j ∉ t →
    S.orth ((row j).right.act p) (∑ k ∈ t, (row k).right.act p)

theorem copy_fit (graphs : Expanders) (transport : Transport Z) (d : Data S g B ε)
    {corner : X → Prop} (proj : ∀ p, corner p → S.proj p)
    {n : ℕ} (hn : 0 < n) (c : Copies S Z corner n) :
    ∃ L : X →L[ℝ] ℝ, ∀ p, corner p → |g p - L p| ≤ 431*ε+B/n := by
  choose L hL using fun j => window_fit graphs transport d (c.window j)
  let M := fun j => (L j).comp (c.row j).entry
  refine ⟨((2:ℝ)/n) • ∑ j, M j,fun p hp => ?_⟩
  let f := fun j => (c.row j).right.act p
  have b := Sharp.copy_sum d f (fun j => (c.row j).right.proj _ (proj p hp)) (c.disjoint p hp)
  have lift (j) : |g p-g (f j)-2*M j p| ≤ 2*215*ε := by
    have h := hL j p (c.visible j p hp)
    have e : value (c.row j) g p = (g p-g (f j))/2 := by
      unfold value odd f
      rw [← c.same j p hp,(c.row j).left.twice]
      ring
    rw [e,abs_le] at h
    unfold M
    rw [ContinuousLinearMap.comp_apply,abs_le]
    constructor <;> linarith
  have a := Sharp.corner_average hn (fun j => g (f j)) (fun j => M j p) b lift
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,
    div_mul_eq_mul_div]
  norm_num at a
  exact a

structure Corner (S : Spectrum X) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  inside : X → Prop
  proj : ∀ p, inside p → S.proj p
  compress : X →L[ℝ] X
  copies : ∀ n : ℕ, 0 < n → Copies S Z inside n

def diagonal (a b : Corner S Z) (p : X) :=
  a.inside (a.compress p) ∧ b.inside (b.compress p) ∧
    S.orth (a.compress p) (b.compress p) ∧ a.compress p + b.compress p = p

theorem diagonal_fit (graphs : Expanders) (transport : Transport Z) (d : Data S g B ε)
    (a b : Corner S Z) (n : ℕ) (hn : 0 < n) :
    ∃ L : X →L[ℝ] ℝ, ∀ p, diagonal a b p → |g p - L p| ≤ 863*ε+2*B/n := by
  obtain ⟨L,l⟩ := copy_fit graphs transport d a.proj hn (a.copies n hn)
  obtain ⟨M,m⟩ := copy_fit graphs transport d b.proj hn (b.copies n hn)
  refine ⟨L.comp a.compress + M.comp b.compress,?_⟩
  rintro p ⟨hp,hq,o,e⟩
  have i := abs_le.mp (l _ hp)
  have j := abs_le.mp (m _ hq)
  have k := d.add _ _ (a.proj _ hp) (b.proj _ hq) o
  unfold defect at k
  rw [e,abs_le] at k
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply]
  rw [mul_div_assoc,abs_le]
  constructor <;> linarith only [i,j,k]

/-- Geometric input independent of the bounded charge, its defect,
and the functional that will be selected. -/
structure Geometry (S : Spectrum X) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  reflection : Reflection S
  left : Corner S Z
  right : Corner S Z
  columns : TwoColumns reflection Z
  blocks : ∀ p, S.proj p → FiveAxes.Blocks S p (reflection.act p)
    (left.compress p+right.compress p) (diagonal left right)

theorem finite_average (graphs : Expanders) (transport : Transport Z) (d : Data S g B ε)
    (h : Geometry S Z) (n : ℕ) (hn : 0 < n) :
    ∃ L : X →L[ℝ] ℝ, Fits S g L (3583*ε+2*B/n) := by
  obtain ⟨A,a⟩ := two_columns graphs transport d h.columns
  obtain ⟨D,b⟩ := diagonal_fit graphs transport d h.left h.right n hn
  refine ⟨A+D.comp (h.left.compress+h.right.compress),fun p hp => ?_⟩
  have i := abs_le.mp (FiveAxes.even d (h.blocks p hp) b)
  have j := abs_le.mp (a p hp)
  unfold odd at j
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply]
  rw [abs_le]
  constructor <;> linarith only [i,j]

/-- Directly pairing complementary binary digits with the two fitted
corners avoids calibrating a separate measure on the coefficient algebra. -/
theorem direct_fit (graphs : Expanders) (transport : Transport Z) (d : Data S g B ε)
    (h : Geometry S Z) : ∃ L : X →L[ℝ] ℝ, Fits S g L (3583*ε) := by
  obtain ⟨L,r,b,m⟩ := Fields.best_exists d
  have cap : r ≤ 3583*ε := by
    by_contra! bad
    obtain ⟨n,hn⟩ := exists_nat_gt (2*B/(r-3583*ε))
    have hb := d.bound_nonneg
    have pos := sub_pos.mpr bad
    have np : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
    obtain ⟨A,k⟩ := finite_average graphs transport d h n (by exact_mod_cast np)
    have t := (div_lt_iff₀ np).mpr
      (show 2*B < (r-3583*ε)*n by rw [mul_comm (r-3583*ε)]; exact (div_lt_iff₀ pos).mp hn)
    linarith [m A _ k]
  exact ⟨L,fun p hp => (b p hp).trans cap⟩

theorem infinite (graphs : Expanders) (transport : Transport Z) (d : Data S g B ε)
    (h : Geometry S Z) : ∃ L : X →L[ℝ] ℝ, Fits S g L (3735*ε) := by
  obtain ⟨L,k⟩ := direct_fit graphs transport d h
  exact ⟨L,fun p hp => (k p hp).trans (by linarith [d.error_nonneg])⟩

end EMG.InfiniteFit
