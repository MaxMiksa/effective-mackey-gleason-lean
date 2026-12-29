import Mathlib.Tactic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

noncomputable section
namespace EMG.Pooled

universe u v

/-- Values of the original datum at the four choices of two reflections. -/
abbrev Readings := Bool → Bool → ℝ

def oddPart (a : Readings) : ℝ :=
  (a false false - a true false - a false true + a true true) / 4

theorem oddPart_flip (a : Readings) :
    oddPart (fun i j => a i (!j)) = -oddPart a := by
  simp only [oddPart, Bool.not_false, Bool.not_true]
  ring

theorem oddPart_split {a b c : Readings} {ε : ℝ}
    (h : ∀ i j, |c i j - a i j - b i j| ≤ ε) :
    |oddPart c - oddPart a - oddPart b| ≤ ε := by
  have h₀ := abs_le.mp (h false false)
  have h₁ := abs_le.mp (h true false)
  have h₂ := abs_le.mp (h false true)
  have h₃ := abs_le.mp (h true true)
  unfold oddPart
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Tests for one rectangle with its prescribed tail. The point is the
rectangular coordinate in a common real normed space. -/
structure Rectangle (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  Test : Type v
  inhabited : Nonempty Test
  point : Test → X
  read : Test → Readings
  flip : Test → Test
  flip_point : ∀ t, point (flip t) = -point t
  flip_read : ∀ t i j, read (flip t) i j = read t i (!j)
  bounded : ∃ K : ℝ, ∀ t, |oddPart (read t)| ≤ K ∧ ‖point t‖ ≤ K

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Rectangle

variable (A : Rectangle.{u,v} X) (L : X →L[ℝ] ℝ)

def residual (t : A.Test) : ℝ := oddPart (A.read t) - L (A.point t)

def loss : ℝ := sSup (Set.range fun t => |A.residual L t|)

def best : ℝ := sInf (Set.range A.loss)

def Fits (r : ℝ) : Prop := ∀ t, |A.residual L t| ≤ r

theorem residual_flip (t : A.Test) : A.residual L (A.flip t) = -A.residual L t := by
  have e : A.read (A.flip t) = fun i j => A.read t i (!j) := by
    funext i j
    exact A.flip_read t i j
  rw [residual, e, oddPart_flip, A.flip_point, map_neg, residual]
  ring

theorem orient (t : A.Test) : ∃ s, A.residual L s = |A.residual L t| := by
  rcases le_total 0 (A.residual L t) with h | h
  · exact ⟨t, (abs_of_nonneg h).symm⟩
  · exact ⟨A.flip t, (A.residual_flip L t).trans (abs_of_nonpos h).symm⟩

theorem residuals_bounded : BddAbove (Set.range fun t => |A.residual L t|) := by
  obtain ⟨K, hK⟩ := A.bounded
  refine ⟨K + ‖L‖ * K, ?_⟩
  rintro _ ⟨t, rfl⟩
  have ht := (L.le_opNorm (A.point t)).trans
    (mul_le_mul_of_nonneg_left (hK t).2 (norm_nonneg L))
  rw [Real.norm_eq_abs] at ht
  exact (abs_sub _ _).trans (add_le_add (hK t).1 ht)

theorem residual_le_loss (t : A.Test) : |A.residual L t| ≤ A.loss L :=
  le_csSup (A.residuals_bounded L) ⟨t, rfl⟩

theorem loss_nonneg : 0 ≤ A.loss L := by
  obtain ⟨t⟩ := A.inhabited
  exact (abs_nonneg _).trans (A.residual_le_loss L t)

theorem loss_le {r : ℝ} (h : A.Fits L r) : A.loss L ≤ r := by
  obtain ⟨t⟩ := A.inhabited
  refine csSup_le ⟨_, t, rfl⟩ ?_
  rintro _ ⟨s, rfl⟩
  exact h s

/-- No maximum is required, and the sign can be chosen after the functional. -/
theorem approach (r : ℝ) (hr : r < A.loss L) : ∃ t, r < A.residual L t := by
  by_contra! h
  apply (not_le_of_gt hr)
  apply A.loss_le
  intro t
  obtain ⟨s, hs⟩ := A.orient L t
  rw [← hs]
  exact h s

theorem best_nonneg : 0 ≤ A.best := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  exact A.loss_nonneg L

theorem best_le_loss : A.best ≤ A.loss L := by
  refine csInf_le ⟨0, ?_⟩ ⟨L, rfl⟩
  rintro _ ⟨M, rfl⟩
  exact A.loss_nonneg M

theorem best_le {r : ℝ} (h : A.Fits L r) : A.best ≤ r :=
  (A.best_le_loss L).trans (A.loss_le L h)

theorem le_best {r : ℝ} (h : ∀ M, r ≤ A.loss M) : r ≤ A.best := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨M, rfl⟩
  exact h M

theorem near_best {r : ℝ} (hr : A.best < r) : ∃ M, A.loss M < r := by
  by_contra! h
  exact (not_le_of_gt hr) (A.le_best h)

end Rectangle

/-- A central sum admits every independent pair of tests. Its coordinate
is exactly additive; each raw reading costs only one binary defect. -/
def Join (A D J : Rectangle.{u,v} X) (ε : ℝ) : Prop :=
  ∀ (a : A.Test) (d : D.Test), ∃ j : J.Test,
    J.point j = A.point a + D.point d ∧
    ∀ i k, |J.read j i k - A.read a i k - D.read d i k| ≤ ε

namespace Join

variable {A B D J T : Rectangle.{u,v} X} {ε : ℝ}

theorem residual_split (h : Join A D J ε) (L : X →L[ℝ] ℝ)
    (a : A.Test) (d : D.Test) :
    ∃ j, |J.residual L j - A.residual L a - D.residual L d| ≤ ε := by
  obtain ⟨j, e, hread⟩ := h a d
  refine ⟨j, ?_⟩
  unfold Rectangle.residual
  rw [e, map_add]
  convert oddPart_split hread using 2
  ring

/-- Independent reversal on the two input bands makes both errors positive. -/
theorem loss_pair (h : Join A D J ε) (L : X →L[ℝ] ℝ) :
    A.loss L + D.loss L ≤ J.loss L + ε := by
  by_contra! bad
  let δ := (A.loss L + D.loss L - (J.loss L + ε)) / 2
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨a, ha⟩ := A.approach L (A.loss L - δ) (by linarith)
  obtain ⟨d, hd⟩ := D.approach L (D.loss L - δ) (by linarith)
  obtain ⟨j, hj⟩ := h.residual_split L a d
  have lo := (abs_le.mp hj).1
  have hi := (abs_le.mp (J.residual_le_loss L j)).2
  unfold δ at ha hd
  linarith

/-- Simultaneous tests on three bands, with the same functional throughout. -/
theorem residual_three (h : Join A D J ε) (k : Join J B T ε)
    (L : X →L[ℝ] ℝ) (a : A.Test) (b : B.Test) (d : D.Test) :
    ∃ t, |A.residual L a| + |B.residual L b| + |D.residual L d| ≤
      T.residual L t + 2 * ε := by
  obtain ⟨a', ha⟩ := A.orient L a
  obtain ⟨b', hb⟩ := B.orient L b
  obtain ⟨d', hd⟩ := D.orient L d
  obtain ⟨j, hj⟩ := h.residual_split L a' d'
  obtain ⟨t, ht⟩ := k.residual_split L j b'
  exact ⟨t, by linarith only [ha, hb, hd, (abs_le.mp hj).1, (abs_le.mp ht).1]⟩

theorem loss_three (h : Join A D J ε) (k : Join J B T ε) (L : X →L[ℝ] ℝ) :
    A.loss L + B.loss L + D.loss L ≤ T.loss L + 2 * ε := by
  by_contra! bad
  let δ := (A.loss L + B.loss L + D.loss L - (T.loss L + 2 * ε)) / 3
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨a, ha⟩ := A.approach L (A.loss L - δ) (by linarith)
  obtain ⟨b, hb⟩ := B.approach L (B.loss L - δ) (by linarith)
  obtain ⟨d, hd⟩ := D.approach L (D.loss L - δ) (by linarith)
  obtain ⟨t, ht⟩ := h.residual_three k L a b d
  have hi := (abs_le.mp (T.residual_le_loss L t)).2
  unfold δ at ha hb hd
  linarith only [ha, hb, hd, ht, hi, le_abs_self (A.residual L a),
    le_abs_self (B.residual L b), le_abs_self (D.residual L d)]

theorem best_pair (h : Join A D J ε) :
    A.best + D.best ≤ J.best + ε := by
  apply (sub_le_iff_le_add).mp
  apply J.le_best
  intro L
  linarith only [A.best_le_loss L, D.best_le_loss L, h.loss_pair L]

theorem best_three (h : Join A D J ε) (k : Join J B T ε) :
    A.best + B.best + D.best ≤ T.best + 2 * ε := by
  apply (sub_le_iff_le_add).mp
  apply T.le_best
  intro L
  linarith only [A.best_le_loss L, B.best_le_loss L, D.best_le_loss L, h.loss_three k L]

end Join

end EMG.Pooled
