import EffectiveMackeyGleason.TightFieldAnchors

noncomputable section
namespace EMG.TightField
open SharpField (Step chord peak_exists)
variable {W Y I T U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum W} {A : Spectrum Y} {h : W → ℝ} {B e H : ℝ} {C : Basis S A I}
  {i : Branch} {P : T → W} {R : U → W × W}

def RankSteps (C : Basis S A I) (P : T → W) (i : Branch) (h : W → ℝ) (e : ℝ) : Prop :=
  ∀ x, ∃ z r, Step (h ∘ P) x z i.rankB (chord 0.886 i.rankB) i.realH e ∧
    Step (h ∘ P) z r i.rankD (chord 0.886 i.rankD) i.realH e ∧ Anchor C h i.realH e (P r)

theorem rank_bound (d : Data S h B e) (k : Calibrated C h e)
    (proj : ∀ x, S.proj (P x)) (test : RankSteps C P i h e) (x : T) :
    |h (P x)| ≤ i.realLine*e := by
  letI : Nonempty T := ⟨x⟩
  obtain ⟨M,hm⟩ := peak_exists (f := h ∘ P) (fun y => d.bound _ (proj y))
  apply (hm.up x).trans
  apply rank_peak i d.error_nonneg hm
  intro y
  obtain ⟨z,r,s,t,a⟩ := test y
  exact ⟨z,r,s,t,a.bound d k⟩

def BlochSteps (C : Basis S A I) (R : U → W × W) (i : Branch) (h : W → ℝ) (e : ℝ) : Prop :=
  ∀ x, ∃ z r, Step (Odd h ∘ R) x z i.blochB (chord 0.88807 i.blochB) i.complexH e ∧
    Step (Odd h ∘ R) z r i.blochD (chord 0.88807 i.blochD) i.complexH e ∧ Axis C (R r)

theorem bloch_bound (d : Data S h B e) (k : Calibrated C h e)
    (proj : ∀ x, S.proj (R x).1 ∧ S.proj (R x).2) (test : BlochSteps C R i h e) (x : U) :
    |Odd h (R x)| ≤ (i.complexPair-30)*e := by
  letI : Nonempty U := ⟨x⟩
  have b (y) : |(Odd h ∘ R) y| ≤ B := by
    simp only [Function.comp_apply,Odd]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (d.bound _ (proj y).1),abs_le.mp (d.bound _ (proj y).2)]
  obtain ⟨M,hm⟩ := peak_exists b
  apply (hm.up x).trans
  apply bloch_peak i d.error_nonneg hm
  intro y
  obtain ⟨z,r,s,t,a⟩ := test y
  exact ⟨z,r,s,t,a.bound d k⟩

def PairSplit (C : Basis S A I) (R : U → W × W) (p : W) : Prop :=
  ∃ x t s, Join S (R x).1 t p ∧ Join S p (R x).2 s ∧ Diag C t ∧ Diag C s

theorem PairSplit.bound {p : W} {K : ℝ} (split : PairSplit C R p)
    (d : Data S h B e) (k : Calibrated C h e)
    (line : ∀ x, |Odd h (R x)| ≤ (K-30)*e) : |h p| ≤ K*e := by
  obtain ⟨x,t,s,j,l,a,b⟩ := split
  have z : PairPieces (h p) ((K-30)*e) e :=
    ⟨_,_,_,_,j.bound d,l.bound d,a.bound k,b.bound k,line x⟩
  linarith [pair_bound z]

def RankSplit (C : Basis S A I) (P : T → W) (p : W) : Prop :=
  ∃ x y t s, Join S (P x) t p ∧ Join S t (P y) s ∧ Diag C s

theorem RankSplit.bound {p : W} {K : ℝ} (split : RankSplit C P p)
    (d : Data S h B e) (k : Calibrated C h e)
    (line : ∀ x, |h (P x)| ≤ K*e) : |h p| ≤ (2*K+31)*e := by
  obtain ⟨x,y,t,s,j,l,a⟩ := split
  have z : FullPieces (h p) (K*e) e :=
    ⟨_,_,_,_,j.bound d,l.bound d,line x,line y,a.bound k⟩
  linarith [full_bound z]

/-- Sign averaging in a fixed basis followed by antisymmetrization. -/
structure Symmetry (S : Spectrum W) (T : Type*) where
  orbit : Fin 8 → T → W × W
  proj : ∀ j x, S.proj (orbit j x).1 ∧ S.proj (orbit j x).2

def Symmetry.eval (F : Symmetry S T) (h : W → ℝ) (x : T) :=
  (∑ j, Odd h (F.orbit j x))/8

theorem Symmetry.bound (F : Symmetry S T) (d : Data S h B e) (x : T) : |F.eval h x| ≤ B := by
  have b (j) : |Odd h (F.orbit j x)| ≤ B := by
    unfold Odd
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (d.bound _ (F.proj j x).1),
      abs_le.mp (d.bound _ (F.proj j x).2)]
  have v := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := Finset.univ) (fun j _ => b j))
  unfold eval
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  norm_num at v
  linarith

def Reflected (S : Spectrum W) (R : U → W × W) (i : Branch) (h : W → ℝ) (e : ℝ)
    (F G : Symmetry S T) : Prop :=
  SharpField.PlaneTest (F.eval h) 0.61803 i.planeB 29 i.realH e ∧
  SharpField.PlaneTest (G.eval h) 0.61803 i.planeB 18 i.realH e ∧
  ∀ x, ∃ a b, Odd h (R x) = F.eval h a + G.eval h b

theorem reflected_bound {F G : Symmetry S T} (d : Data S h B e)
    (test : Reflected S R i h e F G) (x : U) :
    |Odd h (R x)| ≤ (i.realPair-30)*e := by
  obtain ⟨a,b,eq⟩ := test.2.2 x
  letI : Nonempty T := ⟨a⟩
  obtain ⟨M,hm⟩ := peak_exists (F.bound d)
  obtain ⟨N,hn⟩ := peak_exists (G.bound d)
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add (hm.up a) (hn.up b)).trans
    (plane_peak i d.error_nonneg hm hn test.1 test.2.1))

end EMG.TightField
