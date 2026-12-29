import EffectiveMackeyGleason.TightFieldBasis
import EffectiveMackeyGleason.TightField

noncomputable section
namespace EMG.TightField

variable {W Y I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum W} {A : Spectrum Y} {h : W → ℝ} {B e H : ℝ} {C : Basis S A I}

structure Join (S : Spectrum W) (x y z : W) : Prop where
  left : S.proj x
  right : S.proj y
  orth : S.orth x y
  sum : z = x+y

theorem Join.bound {x y z : W} (j : Join S x y z) (d : Data S h B e) :
    |h z-h x-h y| ≤ e := by
  rw [j.sum]
  exact d.add x y j.left j.right j.orth

def Diag (C : Basis S A I) (x : W) : Prop := ∃ p, A.proj p ∧ x = C.standard.push p

theorem Diag.bound {x : W} (a : Diag C x) (k : Calibrated C h e) : |h x| ≤ 29*e := by
  obtain ⟨p,hp,rfl⟩ := a
  exact k.diag p hp

def EqualLine (C : Basis S A I) (x : W) : Prop :=
  ∃ i y t, Swap C i x y ∧ Diag C t ∧ Join S x y t

theorem EqualLine.bound {x : W} (a : EqualLine C x) (d : Data S h B e)
    (k : Calibrated C h e) : |h x| ≤ 33*e := by
  obtain ⟨i,y,t,s,b,j⟩ := a
  have v := equal_pair (k.swap i x y s) (b.bound k) (j.bound d)
  linarith

/-- Three axes and three signed differences in the same scalar copy. -/
def Triple (C : Basis S A I) (h : W → ℝ) (H e : ℝ) (x : W) : Prop :=
  ∃ (a p q : Fin 3 → W), (∀ j, Diag C (a j)) ∧ (∀ j, ∃ i, Swap C i (p j) (q j)) ∧
    |3*h x - ∑ j, (h (a j) + (h (p j)-h (q j)))| ≤ 12*H*e

theorem triple_of_copy {T : Type*} (P : T → W) (x : T) (a p q : Fin 3 → T)
    (diag : ∀ j, Diag C (P (a j))) (sw : ∀ j, ∃ i, Swap C i (P (p j)) (P (q j)))
    (eq : (3:ℝ) • P x = ∑ j, (P (a j) + (P (p j) - P (q j))))
    (s : SharpScalar.Relation (I := Fin 10) P (h ∘ P) (H*e)) :
    Triple C h H e (P x) := by
  refine ⟨P ∘ a,P ∘ p,P ∘ q,diag,sw,?_⟩
  have r := s ![x,a 0,p 0,q 0,a 1,p 1,q 1,a 2,p 2,q 2]
    ![3,-1,-1,1,-1,-1,1,-1,-1,1] (by
      simp [Fin.sum_univ_succ] at eq ⊢
      rw [eq]
      abel)
  norm_num [Fin.sum_univ_succ] at r ⊢
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp r]

theorem Triple.bound {x : W} (t : Triple C h H e x) (k : Calibrated C h e) :
    |h x| ≤ (29+2*18+4*H)*e := by
  obtain ⟨a,p,q,diag,sw,rel⟩ := t
  have term (j) : |h (a j) + (h (p j)-h (q j))| ≤ 65*e := by
    obtain ⟨i,b⟩ := sw j
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp ((diag j).bound k),abs_le.mp (k.swap i _ _ b)]
  have u := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => term j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  norm_num at u
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp u,abs_le.mp rel]

/-- The four three-coordinate directions share one moving sign frame. -/
def Anchor (C : Basis S A I) (h : W → ℝ) (H e : ℝ) (x : W) : Prop :=
  ∃ a b c d t u v w, Diag C a ∧ EqualLine C b ∧ EqualLine C c ∧ EqualLine C d ∧
    Triple C h H e t ∧ Join S a b u ∧ Join S u c v ∧ Join S v d w ∧ Join S w t x

theorem Anchor.bound {x : W} (a : Anchor C h H e x) (d : Data S h B e)
    (k : Calibrated C h e) : |h x| ≤ anchorFee H*e := by
  obtain ⟨_,_,_,_,_,_,_,_,l,m,n,o,t,j₁,j₂,j₃,j₄⟩ := a
  unfold anchorFee
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (l.bound k),abs_le.mp (m.bound d k),
    abs_le.mp (n.bound d k),abs_le.mp (o.bound d k),abs_le.mp (t.bound k),
    abs_le.mp (j₁.bound d),abs_le.mp (j₂.bound d),abs_le.mp (j₃.bound d),abs_le.mp (j₄.bound d)]

def Odd (h : W → ℝ) (x : W × W) := (h x.1 - h x.2)/2

def Merge (S : Spectrum W) (x y z : W × W) : Prop :=
  Join S x.1 y.1 z.1 ∧ Join S x.2 y.2 z.2

theorem Merge.bound {x y z : W × W} (j : Merge S x y z) (d : Data S h B e) :
    |Odd h z - Odd h x - Odd h y| ≤ e := by
  unfold Odd
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (j.1.bound d),abs_le.mp (j.2.bound d)]

def Axis (C : Basis S A I) (r : W × W) : Prop :=
  ∃ a b c t : W × W, Diag C a.1 ∧ Diag C a.2 ∧ (∃ i, Swap C i b.1 b.2) ∧
    (∃ i, Swap C i c.1 c.2) ∧ Merge S a b t ∧ Merge S t c r

theorem Axis.bound {r : W × W} (a : Axis C r) (d : Data S h B e)
    (k : Calibrated C h e) : |Odd h r| ≤ 67*e := by
  obtain ⟨x,y,z,t,p,q,⟨i,u⟩,⟨j,v⟩,l,m⟩ := a
  have b : |Odd h x| ≤ 29*e := by
    unfold Odd
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (p.bound k),abs_le.mp (q.bound k)]
  exact SharpField.gluing_three b (show |Odd h y| ≤ 18*e from k.swap i _ _ u)
    (show |Odd h z| ≤ 18*e from k.swap j _ _ v) (l.bound d) (m.bound d) |>.trans_eq
      (by ring)

end EMG.TightField
