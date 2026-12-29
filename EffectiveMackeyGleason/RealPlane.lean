import EffectiveMackeyGleason.Poles
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Notation

noncomputable section
namespace EMG.RealPlane

open Real Poles

abbrev Vec := Fin 3 → ℝ

def dot (x y : Vec) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

def cross (x y : Vec) : Vec :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

def IsUnitVec (v : Vec) : Prop := dot v v = 1

/-- The Euclidean unit sphere with the finite product topology. -/
abbrev Sphere := {v : Vec // IsUnitVec v}

def matrix (v : Vec) : Fin 3 → Fin 3 → ℝ := fun i j => v i * v j

/-- Image of the unit sphere under the outer square. -/
abbrev Ray : Type := ↥(Set.range (fun v : Sphere => matrix v.val))

def project (v : Vec) (h : IsUnitVec v) : Ray := ⟨matrix v, ⟨⟨v, h⟩, rfl⟩⟩

theorem dot_symm (x y : Vec) : dot x y = dot y x := by unfold dot; ring

theorem dot_add (x y z : Vec) : dot x (y + z) = dot x y + dot x z := by
  simp [dot]; ring

theorem dot_sub (x y z : Vec) : dot x (y - z) = dot x y - dot x z := by
  simp [dot]; ring

theorem dot_smul (x y : Vec) (a : ℝ) : dot x (a • y) = a * dot x y := by
  simp [dot]; ring

theorem smul_dot (x y : Vec) (a : ℝ) : dot (a • x) y = a * dot x y := by
  rw [dot_symm, dot_smul, dot_symm]

theorem sub_dot (x y z : Vec) : dot (x - y) z = dot x z - dot y z := by
  rw [dot_symm, dot_sub, dot_symm z x, dot_symm z y]

theorem add_dot (x y z : Vec) : dot (x + y) z = dot x z + dot y z := by
  rw [dot_symm, dot_add, dot_symm z x, dot_symm z y]

theorem positive (x : Vec) : 0 ≤ dot x x := by
  unfold dot
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem coordinate (x : Vec) (i : Fin 3) : x i ^ 2 ≤ dot x x := by
  unfold dot
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem definite {x : Vec} (h : dot x x = 0) : x = 0 := by
  funext i
  exact sq_eq_zero_iff.mp (le_antisymm ((coordinate x i).trans_eq h) (sq_nonneg _))

theorem cross_left (x y : Vec) : dot x (cross x y) = 0 := by
  simp [cross, dot]; ring

theorem cross_right (x y : Vec) : dot y (cross x y) = 0 := by
  simp [cross, dot]; ring

theorem lagrange (x y : Vec) :
    dot (cross x y) (cross x y) = dot x x * dot y y - dot x y ^ 2 := by
  simp [cross, dot]; ring

theorem triple (x y v : Vec) :
    cross (cross x y) v = dot x v • y - dot y v • x := by
  funext i
  fin_cases i <;> simp [cross, dot] <;> ring

variable {x y z : Vec}

theorem cross_unit (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0) :
    IsUnitVec (cross x y) := by
  unfold IsUnitVec at *
  rw [lagrange, hx, hy, h]
  norm_num

theorem parseval_cross (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0)
    (v : Vec) (hv : IsUnitVec v) :
    dot v x ^ 2 + dot v y ^ 2 + dot v (cross x y) ^ 2 = 1 := by
  have hc := cross_unit hx hy h
  have k := lagrange (cross x y) v
  unfold IsUnitVec at *
  rw [triple, hc, hv, dot_symm (cross x y) v] at k
  simp only [sub_dot, smul_dot, dot_sub, dot_smul, hx, hy, h, dot_symm y x] at k
  rw [dot_symm v x, dot_symm v y]
  linarith

theorem overlap_le (hx : IsUnitVec x) (hy : IsUnitVec y) : dot x y ^ 2 ≤ 1 := by
  have h := positive (cross x y)
  unfold IsUnitVec at *
  rw [lagrange, hx, hy] at h
  linarith

theorem parallel (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y ^ 2 = 1) :
    y = x ∨ y = -x := by
  have he : y - dot x y • x = 0 := by
    apply definite
    unfold IsUnitVec at *
    simp only [sub_dot, smul_dot, dot_sub, dot_smul, hx, hy, dot_symm y x]
    linarith
  have he' := sub_eq_zero.mp he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show dot x y ^ 2 = (1 : ℝ)^2 by simpa using h) with e | e
  · left; simpa [e] using he'
  · right; simpa [e] using he'

theorem compact_sphere : IsCompact {v : Vec | IsUnitVec v} := by
  apply (isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
  · exact isClosed_eq (f := fun v : Vec => dot v v) (g := fun _ => (1 : ℝ))
      (by unfold dot; fun_prop) continuous_const
  · intro v hv
    have bound (i) : -1 ≤ v i ∧ v i ≤ 1 :=
      abs_le.mp ((sq_le_one_iff_abs_le_one _).mp ((coordinate v i).trans_eq hv))
    exact ⟨fun i => (bound i).1, fun i => (bound i).2⟩

theorem matrix_cont : Continuous matrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply i).mul (continuous_apply j)

instance compactRay : CompactSpace Ray := by
  letI : CompactSpace Sphere := isCompact_iff_compactSpace.mp compact_sphere
  exact isCompact_iff_compactSpace.mp (isCompact_range (matrix_cont.comp continuous_subtype_val))

instance inhabitedRay : Nonempty Ray :=
  ⟨project ![1, 0, 0] (by change (1:ℝ)*1 + 0*0 + 0*0 = 1; norm_num)⟩

def overlap (p q : Ray) : ℝ := ∑ i, ∑ j, p.val i j * q.val i j

theorem overlap_cont : Continuous (Function.uncurry overlap) := by
  unfold Function.uncurry overlap
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  have h : Continuous (fun x : Ray => x.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (show Continuous (fun x : Ray => x.val) from continuous_subtype_val))
  exact (h.comp continuous_fst).mul (h.comp continuous_snd)

theorem overlap_project (hx : IsUnitVec x) (hy : IsUnitVec y) :
    overlap (project x hx) (project y hy) = dot x y ^ 2 := by
  simp [overlap, project, matrix, Fin.sum_univ_succ, dot]
  ring

theorem exists_vector (p : Ray) : ∃ v : Vec, ∃ hv : IsUnitVec v, project v hv = p := by
  obtain ⟨v, hv⟩ := p.property
  exact ⟨v.val, v.property, Subtype.ext hv⟩

theorem matrix_neg (v : Vec) : matrix (-v) = matrix v := by
  funext i j
  simp [matrix]

theorem project_eq (hx : IsUnitVec x) (hy : IsUnitVec y) :
    project x hx = project y hy ↔ y = x ∨ y = -x := by
  constructor
  · intro e
    apply parallel hx hy
    rw [← overlap_project hx hy, e, overlap_project]
    unfold IsUnitVec at hy
    rw [hy, one_pow]
  · intro e
    apply Subtype.ext
    change matrix x = matrix y
    rcases e with rfl | rfl
    · rfl
    · exact (matrix_neg x).symm

theorem overlap_unit (p q : Ray) : overlap p q = 1 ↔ p = q := by
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  obtain ⟨w, hw, rfl⟩ := exists_vector q
  constructor
  · rw [overlap_project, project_eq]
    exact parallel hv hw
  · intro e
    rw [e, overlap_project]
    unfold IsUnitVec at hw
    rw [hw, one_pow]

theorem overlap_range (p q : Ray) : overlap p q ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  obtain ⟨w, hw, rfl⟩ := exists_vector q
  rw [overlap_project]
  exact ⟨sq_nonneg _, overlap_le hv hw⟩

theorem overlap_symm (p q : Ray) : overlap p q = overlap q p := by
  simp only [overlap, mul_comm]

theorem frame_cross (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0) :
    Frame overlap (project x hx) (project y hy) (project (cross x y) (cross_unit hx hy h)) := by
  simp [Frame, overlap_project, h, cross_left, cross_right]

theorem complete {p q : Ray} (h : overlap p q = 0) : ∃ r, Frame overlap p q r := by
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  obtain ⟨w, hw, rfl⟩ := exists_vector q
  rw [overlap_project] at h
  exact ⟨_, frame_cross hv hw (sq_eq_zero_iff.mp h)⟩

theorem parseval {p q r : Ray} (h : Frame overlap p q r) (s : Ray) :
    overlap s p + overlap s q + overlap s r = 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  obtain ⟨w, hw, rfl⟩ := exists_vector q
  obtain ⟨u, hu, rfl⟩ := exists_vector r
  obtain ⟨a, ha, rfl⟩ := exists_vector s
  simp only [Frame, overlap_project, sq_eq_zero_iff] at h
  have eq : project u hu = project (cross v w) (cross_unit hv hw h.1) := by
    apply (overlap_unit _ _).mp
    rw [overlap_project]
    have k := parseval_cross hv hw h.1 u hu
    rwa [dot_symm u v, dot_symm u w, h.2.1, h.2.2, zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_add, zero_add] at k
  rw [eq, overlap_project, overlap_project, overlap_project]
  exact parseval_cross hv hw h.1 a ha

/-- Choose the sign in the pole's closed hemisphere. -/
theorem hemisphere (p : Vec) (r : Ray) :
    ∃ v : Vec, ∃ hv : IsUnitVec v, project v hv = r ∧ 0 ≤ dot p v := by
  obtain ⟨v, hv, rfl⟩ := exists_vector r
  rcases le_total 0 (dot p v) with h | h
  · exact ⟨v, hv, rfl, h⟩
  · have hn : IsUnitVec (-v) := by simpa [IsUnitVec, dot] using hv
    refine ⟨-v, hn, Subtype.ext (matrix_neg v), ?_⟩
    have he : dot p (-v) = -dot p v := by simp [dot]; ring
    rw [he]
    exact neg_nonneg.mpr h

theorem residual (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y ^ 2 < 1) :
    ∃ e, IsUnitVec e ∧ dot x e = 0 ∧ dot e y = √(1 - dot x y ^ 2) := by
  let a := dot x y
  let b := √(1 - a ^ 2)
  have hp : 0 < 1 - a ^ 2 := sub_pos.mpr h
  have hb : b ≠ 0 := (sqrt_pos.mpr hp).ne'
  have hb2 : b^2 = 1 - a^2 := sq_sqrt hp.le
  let w := y - a • x
  have h1 : dot x w = 0 := by
    unfold IsUnitVec at hx
    rw [show w = y - a • x from rfl, dot_sub, dot_smul, hx]
    simp [a]
  have h2 : dot w y = b^2 := by
    unfold IsUnitVec at hy
    rw [show w = y - a • x from rfl, sub_dot, smul_dot, hy, hb2]
    unfold a
    ring
  have h3 : dot w w = b^2 := by
    calc
      _ = dot w y - a * dot w x := by rw [← dot_smul, ← dot_sub]
      _ = b^2 := by rw [dot_symm w x, h1, h2]; ring
  refine ⟨b⁻¹ • w, ?_, ?_, ?_⟩
  · unfold IsUnitVec
    rw [smul_dot, dot_smul, h3]
    field_simp
    ring
  · rw [dot_smul, h1, mul_zero]
  · rw [smul_dot, h2]
    change b⁻¹ * b^2 = b
    field_simp
    ring

theorem perpendicular (hx : IsUnitVec x) : ∃ e, IsUnitVec e ∧ dot x e = 0 := by
  let a : Vec := ![1,0,0]
  let b : Vec := ![0,1,0]
  have ha : IsUnitVec a := by change (1:ℝ)*1 + 0*0 + 0*0 = 1; norm_num
  have hb : IsUnitVec b := by change (0:ℝ)*0 + 1*1 + 0*0 = 1; norm_num
  rcases (overlap_le hx ha).eq_or_lt with h | h
  · refine ⟨b, hb, ?_⟩
    have ab : dot a b = 0 := by change (1:ℝ)*0 + 0*1 + 0*0 = 0; norm_num
    rw [dot_symm] at h
    rcases parallel ha hx h with he | he
    · rw [he, ab]
    · rw [he, ← neg_one_smul ℝ a, smul_dot, ab, mul_zero]
  · obtain ⟨e, he, h0, _⟩ := residual hx ha h
    exact ⟨e, he, h0⟩

theorem initial_axis (hx : IsUnitVec x) (hy : IsUnitVec y) :
    ∃ e, IsUnitVec e ∧ dot x e = 0 ∧ dot e y = √(1 - dot x y ^ 2) := by
  rcases (overlap_le hx hy).eq_or_lt with h | h
  · obtain ⟨e, he, h0⟩ := perpendicular hx
    refine ⟨e, he, h0, ?_⟩
    have k := parseval_cross hx he h0 y hy
    rw [dot_symm y x, dot_symm y e, h] at k
    rw [h, sub_self, sqrt_zero]
    nlinarith [sq_nonneg (dot y (cross x e))]
  · exact residual hx hy h

def circle (p e : Vec) (a : ℝ) : Vec := cos a • e + sin a • cross p e

def lift (p e : Vec) (t a : ℝ) : Vec := √t • p + √(1-t) • circle p e a

theorem circle_ortho (h : dot x y = 0) (a : ℝ) : dot x (circle x y a) = 0 := by
  simp [circle, dot_add, dot_smul, h, cross_left]

theorem circle_dot (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0) (a b : ℝ) :
    dot (circle x y a) (circle x y b) = cos (b-a) := by
  have hc := cross_unit hx hy h
  have hk : dot (cross x y) y = 0 := by rw [dot_symm, cross_right]
  unfold IsUnitVec at *
  simp only [circle, add_dot, smul_dot, dot_add, dot_smul, cross_right, hk, hy, hc, cos_sub]
  ring

theorem lift_dot (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0)
    (t u a b : ℝ) :
    dot (lift x y t a) (lift x y u b) = √t * √u + √(1-t) * √(1-u) * cos (b-a) := by
  have h0 : dot (circle x y a) x = 0 := by rw [dot_symm, circle_ortho h]
  have he := circle_dot hx hy h a b
  unfold IsUnitVec at hx
  simp only [lift, add_dot, smul_dot, dot_add, dot_smul, he, hx, h0, circle_ortho h]
  ring

theorem lift_unit (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) : IsUnitVec (lift x y t a) := by
  unfold IsUnitVec
  rw [lift_dot hx hy h, sub_self, cos_zero, mul_one, ← sq, ← sq,
    sq_sqrt ht.1, sq_sqrt (sub_nonneg.mpr ht.2)]
  ring

theorem lift_height (hx : IsUnitVec x) (h : dot x y = 0) (t a : ℝ) :
    dot x (lift x y t a) = √t := by
  unfold IsUnitVec at hx
  simp [lift, dot_add, dot_smul, hx, circle_ortho h]

/-- The value away from the height interval does not enter the coordinate laws. -/
def chart (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0) (t a : ℝ) : Ray :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then project (lift x y t a) (lift_unit hx hy h ht a)
  else project x hx

theorem radial_angle (c d r : ℝ) (hr : 0 ≤ r) (h : c^2 + d^2 = r^2) :
    ∃ a : ℝ, |a| ≤ π ∧ cos a * c + sin a * d = r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hc : c = 0 := by nlinarith [sq_nonneg d]
    exact ⟨0, by simpa using pi_pos.le, by simp [hc]⟩
  have hc : c / r ∈ Set.Icc (-1 : ℝ) 1 := by
    have le : |c| ≤ r := by
      rw [← abs_of_pos hp]
      exact sq_le_sq.mp (by nlinarith [sq_nonneg d])
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [(abs_le.mp le).1]),
      (div_le_iff₀ hp).mpr (by linarith [(abs_le.mp le).2])⟩
  obtain ⟨a, ha, he⟩ := surjOn_cos hc
  have hcos : cos a * r = c := (eq_div_iff hp.ne').mp he
  have hsin : (sin a * r)^2 = d^2 := by
    have ht : (sin a * r)^2 + (cos a * r)^2 = r^2 := by
      rw [mul_pow, mul_pow, ← add_mul, sin_sq_add_cos_sq, one_mul]
    rw [hcos] at ht
    linarith
  have ab : |a| ≤ π := by rw [abs_of_nonneg ha.1]; exact ha.2
  have value (b : ℝ) (hb : cos b * r = c) (hd : sin b * r = d) :
      cos b * c + sin b * d = r := by
    apply mul_right_cancel₀ hp.ne'
    calc
      _ = (cos b * r) * c + (sin b * r) * d := by ring
      _ = r * r := by rw [hb, hd]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin with k | k
  · exact ⟨a, ab, value a hcos k⟩
  · exact ⟨-a, by rwa [abs_neg], value _ (by rwa [cos_neg]) (by rw [sin_neg, neg_mul, k, neg_neg])⟩

theorem chart_hit (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0)
    (hz : IsUnitVec z) (hs : 0 ≤ dot x z) (a : ℝ)
    (ha : cos a * dot y z + sin a * dot (cross x y) z = √(1 - dot x z ^ 2)) :
    chart hx hy h (overlap (project x hx) (project z hz)) a = project z hz := by
  have ht := overlap_range (project x hx) (project z hz)
  rw [chart, dif_pos ht, ← overlap_unit, overlap_project, overlap_project]
  have hc : dot (circle x y a) z = √(1 - dot x z ^ 2) := by
    rw [circle, add_dot, smul_dot, smul_dot, ha]
  rw [lift, add_dot, smul_dot, smul_dot, hc, sqrt_sq hs, ← sq, ← sq,
    sq_sqrt (sub_nonneg.mpr (overlap_le hx hz))]
  ring

theorem chart_cover (hx : IsUnitVec x) (hy : IsUnitVec y) (h : dot x y = 0) (r : Ray) :
    ∃ a : ℝ, |a| ≤ π ∧ chart hx hy h (overlap (project x hx) r) a = r := by
  obtain ⟨v, hv, rfl, hs⟩ := hemisphere x r
  have eq := parseval_cross hx hy h v hv
  rw [dot_symm v x, dot_symm v y, dot_symm v (cross x y)] at eq
  obtain ⟨a, ha, k⟩ := radial_angle (dot y v) (dot (cross x y) v)
    (√(1 - dot x v ^ 2)) (sqrt_nonneg _) (by
      rw [sq_sqrt (sub_nonneg.mpr (overlap_le hx hv))]
      linarith)
  exact ⟨a, ha, chart_hit hx hy h hv hs a k⟩

structure Coordinates (p q : Ray) (f : ℝ → ℝ → Ray) : Prop where
  start : f (overlap p q) 0 = q
  cover : ∀ r, ∃ a : ℝ, |a| ≤ π ∧ f (overlap p r) a = r
  height : ∀ t a, t ∈ Set.Icc (0 : ℝ) 1 → overlap p (f t a) = t
  law : ∀ t u a b, t ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 →
    overlap (f t a) (f u b) =
      (√t * √u + √(1-t) * √(1-u) * cos (b-a))^2

theorem coordinates (p q : Ray) : ∃ f, Coordinates p q f := by
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  obtain ⟨w, hw, rfl, hs⟩ := hemisphere v q
  obtain ⟨e, he, h0, h1⟩ := initial_axis hv hw
  refine ⟨chart hv he h0, ?_, chart_cover hv he h0, ?_, ?_⟩
  · exact chart_hit hv he h0 hw hs 0 (by simp [h1])
  · intro t a ht
    rw [chart, dif_pos ht, overlap_project, lift_height hv h0, sq_sqrt ht.1]
  · intro t u a b ht hu
    rw [chart, chart, dif_pos ht, dif_pos hu, overlap_project, lift_dot hv he h0]

/-- Real projective rays with the metric inherited from their rank-one matrices. -/
def plane : Plane Ray where
  L := overlap
  symm := overlap_symm
  unit := overlap_unit
  range := overlap_range
  cont := overlap_cont
  parseval := parseval
  complete := complete
  pol := fun p q => (coordinates p q).choose
  start := fun p q => (coordinates p q).choose_spec.start
  cover := fun p q => (coordinates p q).choose_spec.cover
  height := fun p q => (coordinates p q).choose_spec.height
  law := fun p q => (coordinates p q).choose_spec.law

theorem plane_project (hx : IsUnitVec x) (hy : IsUnitVec y) :
    plane.L (project x hx) (project y hy) = dot x y ^ 2 :=
  overlap_project hx hy

theorem dot_eq_dotProduct (u v : Vec) : dot u v = dotProduct u v := by
  rw [dotProduct, Fin.sum_univ_three]
  rfl

theorem frame_project (hx : IsUnitVec x) (hy : IsUnitVec y) (hz : IsUnitVec z) :
    Frame plane.L (project x hx) (project y hy) (project z hz) ↔
      dotProduct x y = 0 ∧ dotProduct x z = 0 ∧ dotProduct y z = 0 := by
  simp only [Frame, plane_project, sq_eq_zero_iff, dot_eq_dotProduct]

def quotientMap (v : Sphere) : Ray := project v.val v.property

theorem quotient_fibers (u v : Sphere) :
    quotientMap u = quotientMap v ↔ v.val = u.val ∨ v.val = -u.val :=
  project_eq u.property v.property

theorem quotient_surjective : Function.Surjective quotientMap := by
  intro p
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  exact ⟨⟨v, hv⟩, rfl⟩

/-- The inherited metric gives precisely the antipodal quotient topology. -/
theorem quotient_topology : Topology.IsQuotientMap quotientMap := by
  letI : CompactSpace Sphere := isCompact_iff_compactSpace.mp compact_sphere
  have hc : Continuous quotientMap := by
    exact (matrix_cont.comp (show Continuous (fun x : Sphere => x.val) from
      continuous_subtype_val)).subtype_mk (fun v => ⟨v, rfl⟩)
  exact hc.isClosedMap.isQuotientMap hc quotient_surjective

def projector (p : Ray) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of p.val

theorem projector_project (hx : IsUnitVec x) :
    projector (project x hx) = Matrix.vecMulVec x x := rfl

theorem projector_action (hx : IsUnitVec x) (v : Vec) :
    (projector (project x hx)).mulVec v = dotProduct x v • x := by
  funext i
  change (∑ j, (x i * x j) * v j) = (∑ j, x j * v j) * x i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem projector_range (hx : IsUnitVec x) :
    Set.range (projector (project x hx)).mulVec = Set.range (fun a : ℝ => a • x) := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨dotProduct x u, (projector_action hx u).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨a • x, ?_⟩
    rw [projector_action, ← dot_eq_dotProduct, dot_smul, show dot x x = 1 from hx, mul_one]

theorem projector_trace (p : Ray) : ∑ i, projector p i i = 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  change dotProduct v v = 1
  rw [← dot_eq_dotProduct]
  exact hv

theorem projector_idempotent (p : Ray) : projector p * projector p = projector p := by
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, (v i * v k) * (v k * v j)) = v i * v j
  calc
    _ = (v i * v j) * dotProduct v v := by
      rw [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← dot_eq_dotProduct, show dot v v = 1 from hv, mul_one]

theorem projector_symm (p : Ray) (i j : Fin 3) : projector p i j = projector p j i := by
  obtain ⟨v, hv, rfl⟩ := exists_vector p
  exact mul_comm (v i) (v j)

theorem plane_trace (p q : Ray) :
    plane.L p q = ∑ i, (projector p * projector q) i i := by
  change (∑ i, ∑ j, projector p i j * projector q i j) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [projector_symm q i j]

end EMG.RealPlane
