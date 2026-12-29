import EffectiveMackeyGleason.PooledBudget
import EffectiveMackeyGleason.Flip

noncomputable section
namespace EMG.Pooled

open Operator

universe u
variable {M : Type u} [CStarAlgebra M]

abbrev raw (p : Proj M) : M := p.val.val

def reflect (e p : Proj M) : Proj M :=
  ⟨⟨turn e.property (raw p), (turn_proj e.property p.property).1⟩,
    turn_proj e.property p.property⟩

def switch (e p : Proj M) (i : Bool) : Proj M := if i then reflect e p else p

theorem reflect_twice (e p : Proj M) : reflect e (reflect e p) = p :=
  Subtype.ext (Subtype.ext (turn_twice e.property (raw p)))

theorem switch_reflect (e p : Proj M) (j : Bool) :
    switch e (reflect e p) j = switch e p (!j) := by
  cases j <;> simp [switch, reflect_twice]

theorem reflect_coordinate (e f p : Proj M) (hef : raw e * raw f = 0) :
    raw e * raw (reflect f p) * raw f = -(raw e * raw p * raw f) := by
  have l : raw e * mirror (raw f) = raw e := by
    rw [mirror, mul_sub, mul_sub, mul_one, hef, sub_zero, sub_zero]
  have r : mirror (raw f) * raw f = -raw f := by
    rw [mirror, sub_mul, sub_mul, one_mul, f.property.2, sub_self, zero_sub]
  change raw e * (mirror (raw f) * raw p * mirror (raw f)) * raw f = _
  rw [← mul_assoc, ← mul_assoc, l, mul_assoc _ (mirror (raw f)), r, mul_neg]

/-- A supported pair of orthogonal endpoints and its admissible projections.
Only the reflection in the second endpoint must preserve admissibility. -/
structure Window (M : Type u) [CStarAlgebra M] where
  z : Proj M
  e : Proj M
  f : Proj M
  orthogonal : raw e * raw f = 0
  left : raw z * raw e = raw e
  right : raw z * raw f = raw f
  tests : Set (Proj M)
  zero_mem : zeroProj M ∈ tests
  inside : ∀ p ∈ tests, raw z * raw p = raw p
  stable : ∀ p ∈ tests, reflect f p ∈ tests

namespace Window

variable (A : Window M) {μ : Proj M → ℝ} {B ε : ℝ}

def sample (p : Proj M) (i j : Bool) := switch A.e (switch A.f p j) i

def coordinate (p : Proj M) := (2 : ℝ) • (raw A.e * raw p * raw A.f)

theorem coordinate_norm (p : Proj M) : ‖A.coordinate p‖ ≤ 2 := by
  rw [coordinate, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h := (norm_cut A.f.property _).trans
    ((cut_norm A.e.property _).trans (projection_unit p.property))
  exact mul_le_of_le_one_right (by norm_num) h

def rectangle (d : Datum μ B ε) : Rectangle.{u,u} M where
  Test := A.tests
  inhabited := ⟨⟨zeroProj M, A.zero_mem⟩⟩
  point p := A.coordinate p.val
  read p i j := μ (A.sample p.val i j)
  flip p := ⟨reflect A.f p.val, A.stable _ p.property⟩
  flip_point p := by
    change A.coordinate (reflect A.f p.val) = _
    rw [coordinate, reflect_coordinate _ _ _ A.orthogonal, smul_neg]
    rfl
  flip_read p i j := by
    change μ (A.sample (reflect A.f p.val) i j) = _
    rw [sample, switch_reflect]
    rfl
  bounded := by
    refine ⟨max B 2, fun p => ⟨?_, (A.coordinate_norm p.val).trans (le_max_right _ _)⟩⟩
    apply le_trans _ (le_max_left B 2)
    have h (i j : Bool) := abs_le.mp (d.bound (A.sample p.val i j))
    unfold oddPart
    apply abs_le.mpr
    constructor <;> linarith only [h false false, h true false, h false true, h true true]

end Window

variable {z w a b c p q r : Proj M}

theorem support_right (h : raw z * raw a = raw a) : raw a * raw z = raw a := by
  have t := congrArg star h
  rwa [star_mul, a.property.1, z.property.1] at t

theorem separate (zw : raw z * raw w = 0) (ha : raw z * raw a = raw a)
    (hb : raw w * raw b = raw b) : raw a * raw b = 0 := by
  rw [← support_right ha, ← hb, mul_assoc, ← mul_assoc (raw z), zw, zero_mul, mul_zero]

theorem switch_inside (ha : raw z * raw a = raw a) (hp : raw z * raw p = raw p)
    (i : Bool) : raw z * raw (switch a p i) = raw (switch a p i) := by
  cases i
  · exact hp
  · change raw z * (mirror (raw a) * raw p * mirror (raw a)) =
      mirror (raw a) * raw p * mirror (raw a)
    rw [← mul_assoc, ← mul_assoc]
    have e : raw z * mirror (raw a) = raw z - raw a - raw a := by
      rw [mirror, mul_sub, mul_sub, mul_one, ha]
    rw [e]
    congr 1
    simp only [mirror, sub_mul, hp, one_mul]

theorem turn_restrict (e : raw c = raw a + raw b) (h : raw b * raw p = 0) :
    turn c.property (raw p) = turn a.property (raw p) := by
  have k : raw p * raw b = 0 := reverse_zero b.property p.property h
  have l : mirror (raw c) * raw p = mirror (raw a) * raw p := by
    simp only [mirror, e, sub_mul, add_mul, h, add_zero]
  have t : raw p * mirror (raw c) = raw p * mirror (raw a) := by
    simp only [mirror, e, mul_sub, mul_add, k, add_zero]
  rw [turn_apply, turn_apply, l, mul_assoc, t, mul_assoc]

theorem switch_sum (zw : raw z * raw w = 0) (ha : raw z * raw a = raw a)
    (hb : raw w * raw b = raw b) (hp : raw z * raw p = raw p)
    (hq : raw w * raw q = raw q) (e : raw c = raw a + raw b)
    (s : raw r = raw p + raw q) (i : Bool) :
    raw (switch c r i) = raw (switch a p i) + raw (switch b q i) := by
  cases i
  · exact s
  · change turn c.property (raw r) = turn a.property (raw p) + turn b.property (raw q)
    have bp := separate (reverse_zero z.property w.property zw) hb hp
    have aq := separate zw ha hq
    rw [s, map_add, turn_restrict e bp, turn_restrict (e.trans (add_comm _ _)) aq]

namespace Window

/-- Disjoint supports, additive endpoints, and admissibility of all sums.
No numerical estimate enters the gluing hypotheses. -/
structure Sum (A D J : Window M) : Prop where
  disjoint : raw A.z * raw D.z = 0
  left : raw J.e = raw A.e + raw D.e
  right : raw J.f = raw A.f + raw D.f
  tests : ∀ p ∈ A.tests, ∀ q ∈ D.tests, ∃ r ∈ J.tests, raw r = raw p + raw q

variable {A D J : Window M}

theorem sample_inside (A : Window M) (hp : p ∈ A.tests) (i j : Bool) :
    raw A.z * raw (A.sample p i j) = raw (A.sample p i j) :=
  switch_inside A.left (switch_inside A.right (A.inside p hp) j) i

theorem Sum.samples (h : Sum A D J) (hp : p ∈ A.tests) (hq : q ∈ D.tests)
    (s : raw r = raw p + raw q) (i j : Bool) :
    raw (J.sample r i j) = raw (A.sample p i j) + raw (D.sample q i j) :=
  switch_sum h.disjoint A.left D.left (switch_inside A.right (A.inside p hp) j)
    (switch_inside D.right (D.inside q hq) j) h.left
    (switch_sum h.disjoint A.right D.right (A.inside p hp) (D.inside q hq) h.right s j) i

theorem Sum.coordinates (h : Sum A D J) (hp : p ∈ A.tests) (hq : q ∈ D.tests)
    (s : raw r = raw p + raw q) :
    J.coordinate r = A.coordinate p + D.coordinate q := by
  have rev := reverse_zero A.z.property D.z.property h.disjoint
  have l := separate h.disjoint A.left (D.inside q hq)
  have m := separate rev D.left (A.inside p hp)
  have u := separate h.disjoint (A.inside p hp) D.right
  have v := separate rev (D.inside q hq) A.right
  simp only [coordinate, h.left, h.right, s, mul_add, add_mul, l, m, zero_add, add_zero,
    mul_assoc, u, v, mul_zero, smul_add]

theorem Sum.join {μ : Proj M → ℝ} {B ε : ℝ} (h : Sum A D J) (d : Datum μ B ε) :
    Join (A.rectangle d) (D.rectangle d) (J.rectangle d) ε := by
  intro p q
  obtain ⟨r, hr, s⟩ := h.tests p.val p.property q.val q.property
  refine ⟨⟨r, hr⟩, h.coordinates p.property q.property s, ?_⟩
  intro i j
  exact d.binary (A.sample p.val i j) (D.sample q.val i j) (J.sample r i j)
    (separate h.disjoint (A.sample_inside p.property i j) (D.sample_inside q.property i j))
    (Subtype.ext (h.samples p.property q.property s i j))

end Window

end EMG.Pooled
