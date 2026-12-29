import EffectiveMackeyGleason.SharedAngles
import EffectiveMackeyGleason.TightFieldFit

/-! Calibrated rank-one estimates and two-coordinate restrictions. -/
noncomputable section
namespace EMG.SharedField
open SharedCosts SharedAngles TightField
open SharpField (Step chord peak_exists PlaneTest)

variable {W Y I T U V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Spectrum W} {A : Spectrum Y}
  {C : Basis S A I} {m h : W → ℝ} {B e : ℝ} {b : Bool}
  {P : T → W} {R : U → W × W} {corner : W → Prop}

def RankTest (C : Basis S A I) (P : T → W) (b : Bool) (h : W → ℝ) (e : ℝ) : Prop :=
  ∀ x, ∃ z r, Step (h ∘ P) x z (rankB b) (chord 0.886 (rankB b)) (scalar b) e ∧
    Step (h ∘ P) z r (rankD b) (chord 0.886 (rankD b)) (scalar b) e ∧
    Anchor C h (scalar b) e (P r)

theorem rank_bound (d : Data S h B e) (k : Calibrated C h e)
    (proj : ∀ x, S.proj (P x)) (test : RankTest C P b h e) (x : T) :
    |h (P x)| ≤ rank b * e := by
  letI : Nonempty T := ⟨x⟩
  obtain ⟨M,hm⟩ := peak_exists (f := h ∘ P) (fun y => d.bound _ (proj y))
  apply (hm.up x).trans
  apply SharedAngles.rank_peak b d.error_nonneg hm
  intro y
  obtain ⟨z,r,s,t,a⟩ := test y
  exact ⟨z,r,s,t,a.bound d k⟩

theorem symmetric_bound {p : W} (d : Data S h B e) (k : Calibrated C h e)
    (proj : ∀ x, S.proj (P x)) (test : RankTest C P b h e) (split : RankSplit C P p) :
    |h p| ≤ symmetricThree b * e :=
  split.bound d k (rank_bound d k proj test)

/-- For a single pair the vertical axis is also a balanced coordinate.
Only the central multiples of the two-dimensional unit use the diagonal estimate. -/
def BalancedAxis (C : Basis S A I) (r : W × W) : Prop :=
  ∃ a c d t : W × W, (∃ i, Swap C i a.1 a.2) ∧ (∃ i, Swap C i c.1 c.2) ∧
    (∃ i, Swap C i d.1 d.2) ∧ Merge S a c t ∧ Merge S t d r

theorem BalancedAxis.bound {r : W × W} (a : BalancedAxis C r) (d : Data S h B e)
    (k : Calibrated C h e) : |TightField.Odd h r| ≤ 56*e := by
  obtain ⟨x,y,z,t,⟨i,u⟩,⟨j,v⟩,⟨l,w⟩,p,q⟩ := a
  exact (SharpField.gluing_three (show |TightField.Odd h x| ≤ 18*e from k.swap i _ _ u)
    (show |TightField.Odd h y| ≤ 18*e from k.swap j _ _ v)
    (show |TightField.Odd h z| ≤ 18*e from k.swap l _ _ w) (p.bound d) (q.bound d)).trans_eq (by ring)

def ComplexTest (C : Basis S A I) (R : U → W × W) (b : Bool) (h : W → ℝ) (e : ℝ) : Prop :=
  ∀ x, ∃ z r, Step (TightField.Odd h ∘ R) x z (complexOddB b)
      (chord 0.888073 (complexOddB b)) (scalar b) e ∧
    Step (TightField.Odd h ∘ R) z r (complexOddD b) (chord 0.888073 (complexOddD b)) (scalar b) e ∧
    BalancedAxis C (R r)

theorem complex_bound (d : Data S h B e) (k : Calibrated C h e)
    (proj : ∀ x, S.proj (R x).1 ∧ S.proj (R x).2)
    (test : ComplexTest C R b h e) (x : U) : |TightField.Odd h (R x)| ≤ complexOdd b * e := by
  letI : Nonempty U := ⟨x⟩
  have bound (y) : |(TightField.Odd h ∘ R) y| ≤ B := by
    simp only [Function.comp_apply,TightField.Odd]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (d.bound _ (proj y).1),abs_le.mp (d.bound _ (proj y).2)]
  obtain ⟨M,hm⟩ := peak_exists bound
  apply (hm.up x).trans
  apply complexOdd_peak b d.error_nonneg hm
  intro y
  obtain ⟨z,r,s,t,a⟩ := test y
  exact ⟨z,r,s,t,a.bound d k⟩

def Reflections (S : Spectrum W) (R : U → W × W) (h : W → ℝ) (e : ℝ)
    (F G : Symmetry S V) : Prop :=
  PlaneTest (F.eval h) 0.61803 0.32 18 4 e ∧ PlaneTest (G.eval h) 0.61803 0.32 18 4 e ∧
  ∀ x, ∃ a c, TightField.Odd h (R x) = F.eval h a + G.eval h c

theorem real_borel_bound {F G : Symmetry S V} (d : Data S h B e)
    (test : Reflections S R h e F G) (x : U) : |TightField.Odd h (R x)| ≤ realOdd true * e := by
  obtain ⟨a,c,eq⟩ := test.2.2 x
  letI : Nonempty V := ⟨a⟩
  obtain ⟨M,hm⟩ := peak_exists (F.bound d)
  obtain ⟨N,hn⟩ := peak_exists (G.bound d)
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add (hm.up a) (hn.up c)).trans
    (reflected_peak d.error_nonneg hm hn test.1 test.2.1))

theorem real_unrestricted_bound (d : Data S h B e) (k : Calibrated C h e)
    (proj : ∀ x, S.proj (P x)) (test : RankTest C P false h e)
    (lines : ∀ x, ∃ a c, R x = (P a,P c)) (x : U) : |TightField.Odd h (R x)| ≤ realOdd false * e := by
  obtain ⟨a,c,eq⟩ := lines x
  simp only [eq,TightField.Odd,realOdd,Bool.false_eq_true,if_false]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (rank_bound d k proj test a),
    abs_le.mp (rank_bound d k proj test c)]

variable [Fintype I]

theorem corner_fit {K : ℝ} (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (pair : ∀ p, corner p → PairSplit C R p)
    (test : ∀ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e →
      ∀ x, |TightField.Odd (Fields.residual m φ) (R x)| ≤ K*e) :
    ∃ φ : W →L[ℝ] ℝ, ∀ p, corner p → |m p - φ p| ≤ (K+30)*e := by
  obtain ⟨φ,k⟩ := calibration C hr o d
  refine ⟨φ,fun p hp => ?_⟩
  apply (pair p hp).bound (residual_data d φ) k
  rw [add_sub_cancel_right]
  exact test φ k

theorem complex_corner (b : Bool) (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (proj : ∀ x, S.proj (R x).1 ∧ S.proj (R x).2)
    (pair : ∀ p, corner p → PairSplit C R p)
    (test : ∀ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e →
      ComplexTest C R b (Fields.residual m φ) e) :
    ∃ φ : W →L[ℝ] ℝ, ∀ p, corner p → |m p - φ p| ≤ (complexOdd b+30)*e :=
  corner_fit hr o d pair (fun φ k => complex_bound (residual_data d φ) k proj (test φ k))

theorem real_corner_unrestricted (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (proj : ∀ x, S.proj (P x)) (lines : ∀ x, ∃ a c, R x = (P a,P c))
    (pair : ∀ p, corner p → PairSplit C R p)
    (test : ∀ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e →
      RankTest C P false (Fields.residual m φ) e) :
    ∃ φ : W →L[ℝ] ℝ, ∀ p, corner p → |m p - φ p| ≤ (realOdd false+30)*e :=
  corner_fit hr o d pair (fun φ k =>
    real_unrestricted_bound (residual_data d φ) k proj (test φ k) lines)

theorem real_corner_borel (hr : Fields.Refinable A)
    (o : Charges.OrthogonalSums A) (d : Data S m B e)
    (pair : ∀ p, corner p → PairSplit C R p) (F G : Symmetry S V)
    (test : ∀ φ : W →L[ℝ] ℝ, Calibrated C (Fields.residual m φ) e →
      Reflections S R (Fields.residual m φ) e F G) :
    ∃ φ : W →L[ℝ] ℝ, ∀ p, corner p → |m p - φ p| ≤ (realOdd true+30)*e :=
  corner_fit hr o d pair (fun φ k => real_borel_bound (residual_data d φ) (test φ k))

end EMG.SharedField
