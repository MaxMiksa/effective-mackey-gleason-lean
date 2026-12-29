import EffectiveMackeyGleason.RectanglePath
import EffectiveMackeyGleason.RowGeometry

noncomputable section
namespace EMG.OrthogonalRows

open Operator
open scoped BigOperators

def angle : ℝ := Real.sqrt 3 / 2
def radius (t : ℝ) := Real.sqrt (1 + t^2 - 2 * angle * t)
def anchor (H : ℝ) := 1 + angle * 24 + (1 + angle + 1/2) * H
def axial (H t : ℝ) :=
  ((1 + t + radius t) * H + t * anchor H) / (1 - radius t)
def rowCost (H t : ℝ) := 2 * (1 + Real.sqrt 2) * (axial H t + H) + 4 * 24
def Br (q : ℝ) := 16.38710 * q
def B1 (realCase : Bool) (complexTwo realTwo : ℝ) :=
  if realCase then 2 * realTwo + 10 * complexTwo + 6 * 41 else 2 * complexTwo
def Bl (single realThree : ℝ) := 3 * single + 12 * realThree
def E (k B boot : ℝ) := k * (2 * (4 + boot) + B / 2)

theorem angle_range : 0.8660254 ≤ angle ∧ angle ≤ 0.86602541 := by
  unfold angle
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h' := Real.sqrt_nonneg 3
  constructor <;> nlinarith

theorem angle_identity : 2 * angle ^ 2 - 1 = 1/2 := by
  unfold angle
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem radius_pos (t : ℝ) : 0 < radius t := by
  apply Real.sqrt_pos.2
  nlinarith [angle_identity, sq_nonneg (t - angle)]

theorem axial_nonneg {H t : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t) (hr : radius t < 1) :
    0 ≤ axial H t := by
  have ha : 0 ≤ angle := by linarith [angle_range.1]
  have hw := radius_pos t
  have hd := sub_pos.mpr hr
  unfold axial anchor
  positivity

theorem certify {H t w q : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t)
    (hw : 0 ≤ w) (hw' : w < 1)
    (hs : 1 + t^2 - 2 * 0.8660254 * t ≤ w^2)
    (hq : 96 ≤ q)
    (hc : 2 * (1 + (1.414214 : ℝ)) *
      ((2 + t) * H + t * (1 + 0.86602541 * 24 + (1 + 0.86602541 + 1/2) * H))
        ≤ (q - 96) * (1 - w)) :
    radius t < 1 ∧ rowCost H t ≤ q := by
  have hr : radius t ≤ w := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hw, by nlinarith [mul_le_mul_of_nonneg_right angle_range.1 ht]⟩
  have lt := hr.trans_lt hw'
  refine ⟨lt, ?_⟩
  have hs2 : Real.sqrt 2 ≤ 1.414214 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hA : anchor H ≤ 1 + 0.86602541 * 24 + (1 + 0.86602541 + 1/2) * H := by
    unfold anchor
    nlinarith [angle_range.2, mul_le_mul_of_nonneg_right angle_range.2 hH]
  have le := mul_le_mul_of_nonneg_left hA ht
  have right := mul_le_mul_of_nonneg_left (sub_le_sub_left hr 1) (sub_nonneg.mpr hq)
  have pos := add_nonneg (axial_nonneg hH ht lt) hH
  unfold rowCost
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hs2) (show (0:ℝ) ≤ 2 by norm_num)) pos
  refine le_trans (add_le_add hmul le_rfl) ?_
  rw [← le_sub_iff_add_le, axial, div_add' _ _ _ (ne_of_gt (sub_pos.mpr lt)),
    ← mul_div_assoc, div_le_iff₀ (sub_pos.mpr lt)]
  linarith only [hc, right, le]

theorem complexU : radius 0.655 < 1 ∧ rowCost 150 0.655 ≤ 6907 := by
  apply certify (w := 0.5427078) <;> norm_num

theorem complexB : radius 0.49 < 1 ∧ rowCost 6 0.49 ≤ 517 := by
  apply certify (w := 0.6256158) <;> norm_num

theorem realU : radius 0.655 < 1 ∧ rowCost 163.3 0.655 ≤ 7497 := by
  apply certify (w := 0.5427078) <;> norm_num

theorem realB : radius 0.49 < 1 ∧ rowCost 6.7 0.49 ≤ 550 := by
  apply certify (w := 0.6256158) <;> norm_num

section Algebra

variable {A : Type*} [Ring A] [StarRing A]

def gram (x y : Fin 2 → A) (i j : Fin 2) := x i * star (y j)
def combine (R : Fin 2 → Fin 2 → A) (v : Fin 2 → A) (i : Fin 2) :=
  R i 0 * v 0 + R i 1 * v 1

/-- Multiply a square root in the corner by two reserved copies. -/
theorem fill {e : A} (w v : Fin 2 → A) (R : Fin 2 → Fin 2 → A)
    (copies : ∀ i j, gram v v i j = if i = j then e else 0)
    (free : ∀ i j, gram w v i j = 0)
    (corner : ∀ i j, R i j * e = R i j)
    (root : ∀ i j, R i 0 * star (R j 0) + R i 1 * star (R j 1) =
      (if i = j then e else 0) - gram w w i j) :
    (∀ i j, gram w (combine R v) i j = 0) ∧
    ∀ i j, gram w w i j + gram (combine R v) (combine R v) i j =
      if i = j then e else 0 := by
  unfold gram at *
  constructor
  · intro i j
    simp only [combine, star_add, star_mul, mul_add, ← mul_assoc, free, zero_mul, add_zero]
  intro i j
  have atom (k l : Fin 2) :
      R i k * v k * star (R j l * v l) =
      if k = l then R i k * star (R j l) else 0 := by
    rw [star_mul, ← mul_assoc, mul_assoc (R i k), copies]
    split <;> simp [corner]
  unfold combine
  rw [star_add, add_mul, mul_add, mul_add, atom, atom, atom, atom]
  simp [root]

theorem both_signs {e : A} {w b : Fin 2 → A}
    (free : ∀ i j, gram w b i j = 0)
    (diag : ∀ i j, gram w w i j + gram b b i j = if i = j then e else 0)
    (i j : Fin 2) :
    (w i + b i) * star (w j + b j) = (if i = j then e else 0) ∧
    (w i - b i) * star (w j - b j) = (if i = j then e else 0) := by
  unfold gram at *
  have rev : b i * star (w j) = 0 := by simpa using congrArg star (free j i)
  simp only [star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub, free, rev,
    add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add, diag, and_self]

variable [Algebra ℝ A] [StarModule ℝ A]

def mix (a b : ℝ) (x : Fin 2 → A) := a • x 0 + b • x 1

theorem mix_gram {e : A} {x : Fin 2 → A} {a b : ℝ} (h : a^2 + b^2 = 1)
    (hx : ∀ i j, gram x x i j = if i = j then e else 0) :
    mix a b x * star (mix a b x) = e := by
  unfold gram at hx
  simp [mix, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hx,
    smul_smul, ← add_smul, ← sq, h]

theorem mix_free {x y : Fin 2 → A} (a b : ℝ) (hx : ∀ i j, gram x y i j = 0) :
    mix a b x * star (mix a b y) = 0 := by
  unfold gram at hx
  simp [mix, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hx]

end Algebra

theorem high_anchor {H ε z r u : ℝ}
    (ha : |r| ≤ 24 * ε) (hu : u = 0)
    (hz : |z - angle * r - 1/2 * u| ≤ (1 + angle + 1/2) * H * ε) :
    |z| ≤ (angle * 24 + (1 + angle + 1/2) * H) * ε := by
  have pos : 0 ≤ angle := by linarith [angle_range.1]
  rw [abs_le] at ha hz ⊢
  subst u
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha.1 pos,
    mul_le_mul_of_nonneg_left ha.2 pos]

/-- The index includes the spectral patch, so the remainder may change patches. -/
theorem axial_bound {I : Type*} {H t ε : ℝ} (ht : 0 ≤ t) (hr : radius t < 1)
    (g : I → ℝ) (bounded : BddAbove (Set.range fun i => |g i|))
    (step : ∀ i, ∃ (j : I) (z z₀ z₁ : ℝ), z₀ = 0 ∧
      |z₁| ≤ (angle * 24 + (1 + angle + 1/2) * H) * ε ∧
      |z - z₀ - z₁| ≤ ε ∧
      |g i - t * z - radius t * g j| ≤ (1 + t + radius t) * H * ε)
    (p : I) : |g p| ≤ axial H t * ε := by
  let S := Set.range fun i => |g i|
  have ub (i : I) : |g i| ≤ sSup S := le_csSup bounded ⟨i, rfl⟩
  have recu : sSup S ≤ ((1 + t + radius t) * H + t * anchor H) * ε +
      radius t * sSup S := by
    refine csSup_le (s := S) ⟨|g p|, p, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨j,z,z₀,z₁,rfl,h1,h2,h3⟩ := step i
    have hz : |z| ≤ anchor H * ε := by
      unfold anchor
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hj := abs_le.mp (ub j)
    have hw := (radius_pos t).le
    rw [abs_le] at hz h3 ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_left hz.1 ht,
      mul_le_mul_of_nonneg_left hz.2 ht, mul_le_mul_of_nonneg_left hj.1 hw,
      mul_le_mul_of_nonneg_left hj.2 hw]
  apply (ub p).trans
  rw [axial, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hr)]
  linarith

theorem digit_bound {j ν : ℕ → ℝ} {x y ε : ℝ}
    (hj : HasSum (fun n => weight n * j n) x)
    (hν : HasSum (fun n => weight n * ν n) y)
    (hd : ∀ n, |j n - ν n| ≤ 24 * ε) : |x - y| ≤ 24 * ε := by
  have up := weight_sum.mul_right (24 * ε)
  have lo := weight_sum.mul_right (-(24 * ε))
  rw [one_mul] at up lo
  rw [abs_le]
  constructor
  · apply hasSum_le _ lo (hj.sub hν)
    intro n
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hd n)).1 (weight_nonneg n)
  · apply hasSum_le _ (hj.sub hν) up
    intro n
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hd n)).2 (weight_nonneg n)

theorem midpoint {plus minus center x y m ε r : ℝ} (hr : 0 ≤ r)
    (bin : center = 2 * r * x)
    (hd : |x - y| ≤ 24 * ε)
    (hg : |(plus / 2 + minus / 2) / 2 - r * y| ≤ m * ε) :
    |(plus + minus) / 2 - center| ≤ 2 * (m + 24 * r) * ε := by
  rw [abs_le] at hd hg ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hd.1 hr,
    mul_le_mul_of_nonneg_left hd.2 hr]

theorem two_sign_estimate {H t ε a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (unit : a^2 + b^2 = 1) (hH : 0 ≤ H) (ht : 0 ≤ t) (hr : radius t < 1)
    (hε : 0 ≤ ε) {x y z xp xm yp ym zp zm : ℝ}
    (plus : |zp/2 - a * (xp/2) - b * (yp/2)| ≤ (1+a+b) * H * ε)
    (minus : |zm/2 - a * (xm/2) - b * (ym/2)| ≤ (1+a+b) * H * ε)
    (hx : |(xp+xm)/2 - x| ≤ 2 * (axial H t + 24*a) * ε)
    (hy : |(yp+ym)/2 - y| ≤ 2 * (axial H t + 24*b) * ε)
    (hz : |(zp+zm)/2 - z| ≤ 2 * (axial H t + 24) * ε) :
    |z - a*x - b*y| ≤ rowCost H t * ε := by
  have hs : a + b ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt (by positivity) (by norm_num)).mpr
    nlinarith [sq_nonneg (a-b)]
  have aux := mul_le_mul_of_nonneg_right hs
    (mul_nonneg (add_nonneg (axial_nonneg hH ht hr) hH) hε)
  have iden : (a^2+b^2)*ε = 1*ε := by rw [unit]
  rw [abs_le] at plus minus hx hy hz ⊢
  unfold rowCost
  constructor <;> linarith only [plus.1,plus.2,minus.1,minus.2,hz.1,hz.2,aux,iden,
    mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hx.2 ha,
    mul_le_mul_of_nonneg_left hy.1 hb, mul_le_mul_of_nonneg_left hy.2 hb]

section Normalization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem normalize {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (s a b : ℝ) (u v : X), 0 < s ∧ 0 ≤ a ∧ 0 ≤ b ∧
      s = ‖x‖ + ‖y‖ ∧ a^2 + b^2 = 1 ∧ ‖u‖ = a ∧ ‖v‖ = b ∧
      x = s • (a • u) ∧ y = s • (b • v) ∧ ‖a • u + b • v‖ ≤ 1 := by
  let s := ‖x‖ + ‖y‖
  have hs : 0 < s := by unfold s; positivity
  have one (z : X) (hz : z ≠ 0) :
      ∃ (c : ℝ) (u : X), 0 ≤ c ∧ c^2 = ‖z‖ / s ∧ ‖u‖ = c ∧ z = s • (c • u) := by
    let c := Real.sqrt (‖z‖ / s)
    have hc : 0 < c := by unfold c; positivity
    have sqc : c^2 = ‖z‖ / s := Real.sq_sqrt (by positivity)
    refine ⟨c, (s*c)⁻¹ • z, hc.le, sqc, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_eq_iff (by positivity)]
      linarith [(eq_div_iff hs.ne').mp sqc]
    · rw [← mul_smul, smul_inv_smul₀ (by positivity)]
  obtain ⟨a,u,ha,ha2,hu,ex⟩ := one x hx
  obtain ⟨b,v,hb,hb2,hv,ey⟩ := one y hy
  have hab : a^2 + b^2 = 1 := by rw [ha2,hb2,← add_div]; exact div_self hs.ne'
  refine ⟨s,a,b,u,v,hs,ha,hb,rfl,hab,hu,hv,ex,ey,(norm_add_le _ _).trans ?_⟩
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hu, hv]
  nlinarith

end Normalization

section Lift

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]

/-- The input consists of copies and a corner factor, not completed rows. -/
def Completion (e f : A) : Prop :=
  ∀ w : Fin 2 → A, ‖w 0‖^2 + ‖w 1‖^2 = 1 →
    e * w 0 = w 0 → e * w 1 = w 1 → w 0 * e = 0 → w 1 * e = 0 →
    w 0 * f = w 0 → w 1 * f = w 1 →
    ∃ (v : Fin 2 → A) (R : Fin 2 → Fin 2 → A),
      (∀ i j, gram v v i j = if i = j then e else 0) ∧
      (∀ i j, gram w v i j = 0) ∧ (∀ i, v i * e = 0) ∧
      (∀ i j, R i j * e = R i j) ∧
      ∀ i j, R i 0 * star (R j 0) + R i 1 * star (R j 1) =
        (if i = j then e else 0) - gram w w i j

def PlaneTest (G : A → ℝ) (e : A) (H ε : ℝ) : Prop :=
  ∀ (x : Fin 2 → A), (∀ i, x i * e = 0) →
    (∀ i j, gram x x i j = if i = j then e else 0) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a^2 + b^2 = 1 →
      |G (mix a b x)/2 - a * (G (x 0)/2) - b * (G (x 1)/2)| ≤ (1+a+b) * H * ε

def CenterTest (G : A → ℝ) (e : A) (m ε : ℝ) : Prop :=
  ∀ w b : A, w * e = 0 → b * e = 0 → w * star b = 0 →
    (w+b) * star (w+b) = e → (w-b) * star (w-b) = e →
    |(G (w+b) + G (w-b))/2 - G w| ≤ 2 * (m + 24 * ‖w‖) * ε

theorem normalized_lift {G : A → ℝ} {e : A} {H t ε a b : ℝ}
    {f : A} (comp : Completion e f) (plane : PlaneTest G e H ε) (mid : CenterTest G e (axial H t) ε)
    (hH : 0 ≤ H) (ht : 0 ≤ t) (hr : radius t < 1) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a^2 + b^2 = 1)
    (w : Fin 2 → A) (h0 : ‖w 0‖ = a) (h1 : ‖w 1‖ = b) (hs : ‖mix a b w‖ ≤ 1)
    (left : ∀ i, e * w i = w i) (right : ∀ i, w i * e = 0) (support : ∀ i, w i * f = w i) :
    |G (mix a b w) - a * G (w 0) - b * G (w 1)| ≤ rowCost H t * ε := by
  obtain ⟨v,R,hv,fr,ve,cor,sqR⟩ := comp w (by rw [h0,h1,unit])
    (left 0) (left 1) (right 0) (right 1) (support 0) (support 1)
  obtain ⟨free,diag⟩ := fill w v R hv fr cor sqR
  let c := combine R v
  have ce (i : Fin 2) : c i * e = 0 := by simp [c,combine,add_mul,mul_assoc,ve]
  let u := fun i => w i + c i
  let d := fun i => w i - c i
  have gu : ∀ i j, gram u u i j = if i = j then e else 0 :=
    fun i j => (both_signs free diag i j).1
  have gd : ∀ i j, gram d d i j = if i = j then e else 0 :=
    fun i j => (both_signs free diag i j).2
  have plus := plane u (by intro i; simp [u,add_mul,right,ce]) gu a b ha hb unit
  have minus := plane d (by intro i; simp [d,sub_mul,right,ce]) gd a b ha hb unit
  have each (i : Fin 2) :
      |(G (u i) + G (d i))/2 - G (w i)| ≤ 2 * (axial H t + 24 * ‖w i‖) * ε :=
    mid _ _ (right i) (ce i) (free i i) (by simpa [gram,u] using gu i i) (by simpa [gram,d] using gd i i)
  have eu : mix a b u = mix a b w + mix a b c := by
    simp only [mix,u,smul_add]; abel
  have ed : mix a b d = mix a b w - mix a b c := by
    simp only [mix,d,smul_sub]; abel
  have both := mid (mix a b w) (mix a b c)
    (by simp [mix,add_mul,smul_mul_assoc,right]) (by simp [mix,add_mul,smul_mul_assoc,ce])
    (mix_free a b free) (by rw [← eu]; exact mix_gram unit gu)
    (by rw [← ed]; exact mix_gram unit gd)
  rw [← eu, ← ed] at both
  apply two_sign_estimate ha hb unit hH ht hr hε plus minus
  · simpa only [h0] using each 0
  · simpa only [h1] using each 1
  · exact both.trans (mul_le_mul_of_nonneg_right (by linarith) hε)

end Lift

section Rectangle

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]
variable {e f : A} {G : A → ℝ} {H t ε q : ℝ}

theorem rectangle_defect (comp : Completion e f)
    (plane : PlaneTest G e H ε) (mid : CenterTest G e (axial H t) ε)
    (hH : 0 ≤ H) (ht : 0 ≤ t) (hr : radius t < 1) (hε : 0 ≤ ε)
    (hg : Homog G) (hq : 0 ≤ q) (price : rowCost H t ≤ q)
    {x y : A} (lx : e*x=x) (ly : e*y=y) (rx : x*e=0) (ry : y*e=0)
    (fx : x*f=x) (fy : y*f=y) :
    |defect G x y| ≤ q * ε * (‖x‖ + ‖y‖) := by
  have zero : G 0 = 0 := by simpa using hg 0 0
  by_cases hx : x = 0
  · subst x; simp [defect,zero]; positivity
  by_cases hy : y = 0
  · subst y; simp [defect,zero]; positivity
  obtain ⟨s,a,b,u,v,hs,ha,hb,eq,unit,hu,hv,ex,ey,hn⟩ := normalize hx hy
  have au : a ≠ 0 := by intro h; apply hx; simpa [h] using ex
  have bv : b ≠ 0 := by intro h; apply hy; simpa [h] using ey
  have eu : e*u=u ∧ u*e=0 ∧ u*f=u := by
    rw [ex] at lx rx fx
    simpa only [mul_smul_comm, smul_mul_assoc, smul_right_inj hs.ne',
      smul_right_inj au, smul_eq_zero, hs.ne', au, false_or] using And.intro lx (And.intro rx fx)
  have ev : e*v=v ∧ v*e=0 ∧ v*f=v := by
    rw [ey] at ly ry fy
    simpa only [mul_smul_comm, smul_mul_assoc, smul_right_inj hs.ne',
      smul_right_inj bv, smul_eq_zero, hs.ne', bv, false_or] using And.intro ly (And.intro ry fy)
  have est := normalized_lift comp plane mid hH ht hr hε ha hb unit ![u,v] hu hv hn
    (by intro i; fin_cases i; exact eu.1; exact ev.1)
    (by intro i; fin_cases i; exact eu.2.1; exact ev.2.1)
    (by intro i; fin_cases i; exact eu.2.2; exact ev.2.2)
  change |G (a • u + b • v) - a * G u - b * G v| ≤ _ at est
  rw [defect, ← eq, ex, ey, ← smul_add, hg, hg, hg, hg, hg, ← mul_sub, ← mul_sub,
    abs_mul, abs_of_pos hs, mul_comm (q*ε)]
  exact mul_le_mul_of_nonneg_left (est.trans (mul_le_mul_of_nonneg_right price hε)) hs.le

theorem rectangle_fit (comp : Completion e f)
    (plane : PlaneTest G e H ε) (mid : CenterTest G e (axial H t) ε)
    (hH : 0 ≤ H) (ht : 0 ≤ t) (hr : radius t < 1) (hε : 0 ≤ ε)
    (hg : Homog G) (hq : 0 ≤ q) (price : rowCost H t ≤ q)
    (he : e * e = e) (hf : f * f = f) (orth : f * e = 0)
    (en : ‖e‖ ≤ 1) (fn : ‖f‖ ≤ 1)
    {C : ℝ} (hc : 0 ≤ C) (growth : Growth G C)
    (k : Kzero A 16.38710) :
    ∃ L : A →L[ℝ] ℝ, Growth (fun x => G (e*x*f) - L x) (Br q * ε) := by
  let T := fun x => e*x*f
  have contract (x : A) : ‖T x‖ ≤ ‖x‖ := by
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) fn).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) en))
  have h : Homog (G ∘ T) := by
    intro a x
    simp only [Function.comp_apply,T,mul_smul_comm,smul_mul_assoc,hg a]
  have bound : Growth (G ∘ T) C :=
    fun x => (growth _).trans (mul_le_mul_of_nonneg_left (contract x) hc)
  have defc : Quasi (G ∘ T) (q*ε) := by
    intro x y
    have est := rectangle_defect comp plane mid hH ht hr hε hg hq price
      (x := T x) (y := T y)
      (by simp [T,← mul_assoc,he]) (by simp [T,← mul_assoc,he])
      (by simp [T,mul_assoc,orth]) (by simp [T,mul_assoc,orth])
      (by simp [T,mul_assoc,hf]) (by simp [T,mul_assoc,hf])
    have hh := est.trans (mul_le_mul_of_nonneg_left (add_le_add (contract x) (contract y))
      (mul_nonneg hq hε))
    simpa only [defect,Function.comp_apply,T,mul_add,add_mul] using hh
  obtain ⟨L,hL⟩ := k.2 h bound (mul_nonneg hq hε) defc
  rw [Br,mul_assoc]
  exact ⟨L,hL⟩

end Rectangle

section Factor

variable {A : Type*} [Ring A] [StarRing A]

def kernel (w : Fin 2 → A) (d : A) (i j : Fin 2) := w i * d * star (w j)

def factor (e : A) (w : Fin 2 → A) (d : A) (i j : Fin 2) :=
  (if i = j then e else 0) - kernel w d i j

theorem factor_right {e : A} (he : star e = e) (ee : e*e=e)
    (w : Fin 2 → A) (left : ∀ i, e * w i = w i) (d : A) (i j : Fin 2) :
    factor e w d i j * e = factor e w d i j := by
  have r : star (w j) * e = star (w j) := by simpa [he] using congrArg star (left j)
  unfold factor kernel
  rw [sub_mul, mul_assoc (w i * d), r]
  split <;> simp [ee]

theorem factor_gram {e : A} (he : star e = e) (ee : e*e=e)
    (w : Fin 2 → A) (left : ∀ i, e * w i = w i) {d : A} (hd : star d = d)
    (eq : d * (star (w 0)*w 0 + star (w 1)*w 1) * d = d + d - 1)
    (i j : Fin 2) :
    factor e w d i 0 * star (factor e w d j 0) +
      factor e w d i 1 * star (factor e w d j 1) =
      (if i = j then e else 0) - gram w w i j := by
  have rev (k l : Fin 2) : star (factor e w d k l) = factor e w d l k := by
    simp [factor,kernel,star_sub,star_mul,hd,he,eq_comm,mul_assoc,apply_ite star]
  have square : kernel w d i 0 * kernel w d 0 j + kernel w d i 1 * kernel w d 1 j =
      kernel w d i j + kernel w d i j - gram w w i j := by
    have h := congrArg (fun z => w i * z * star (w j)) eq
    simpa only [kernel,gram,mul_add,add_mul,mul_sub,sub_mul,mul_one,mul_assoc,one_mul] using h
  have kl (k l : Fin 2) : e * kernel w d k l = kernel w d k l := by
    simp only [kernel,← mul_assoc,left]
  have kr (k l : Fin 2) : kernel w d k l * e = kernel w d k l := by
    have r : star (w l) * e = star (w l) := by simpa [he] using congrArg star (left l)
    rw [kernel,mul_assoc (w k * d),r]
  rw [rev,rev]
  fin_cases i <;> fin_cases j <;>
    simp [factor,sub_mul,mul_sub,kl,kr,ee] at square ⊢ <;>
    linear_combination (norm := abel) square

end Factor

section Calculus

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]
  [CompleteSpace A] [NormOneClass A] [CStarRing A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

omit [StarModule ℝ A] [CStarRing A] in
/-- Scalar calculus on the right corner computes the two-row defect root. -/
theorem right_kernel {x : A} (hx : IsSelfAdjoint x) (hn : ‖x‖ ≤ 1) :
    ∃ d : A, star d = d ∧ d * x * d = d + d - 1 := by
  let f : ℝ → ℝ := fun t => (1 + Real.sqrt (1-t))⁻¹
  have cf : Continuous f := by
    unfold f
    apply Continuous.inv₀
    · fun_prop
    · intro t; positivity
  refine ⟨cfc f x, (show IsSelfAdjoint (cfc f x) from cfc_predicate f x).star_eq, ?_⟩
  have eq : cfc (fun t : ℝ => f t * id t * f t) x =
      cfc (fun t : ℝ => f t + f t - 1) x := by
    apply cfc_congr
    intro t ht
    have le := (spectrum.norm_le_norm_of_mem ht).trans hn
    rw [Real.norm_eq_abs] at le
    have sqt := Real.sq_sqrt (sub_nonneg.mpr (abs_le.mp le).2)
    have hp : 0 < 1 + Real.sqrt (1-t) := by positivity
    simp only [f,id_eq]
    field_simp
    nlinarith
  rw [cfc_mul (fun t => f t * id t) f x (cf.mul continuous_id).continuousOn cf.continuousOn,
    cfc_mul f id x cf.continuousOn continuous_id.continuousOn, cfc_id ℝ x hx,
    cfc_sub (fun t => f t + f t) (fun _ => 1) x (cf.add cf).continuousOn
      continuous_const.continuousOn, cfc_add x f f cf.continuousOn cf.continuousOn,
    cfc_const_one ℝ x hx] at eq
  exact eq

omit [StarModule ℝ A] in
theorem completion_of_copies {e f : A} (he : star e = e) (ee : e * e = e)
    (copies : ∀ w : Fin 2 → A, (∀ i, e * w i = w i) → (∀ i, w i * e = 0) →
      (∀ i, w i * f = w i) →
      ∃ v : Fin 2 → A, (∀ i j, gram v v i j = if i = j then e else 0) ∧
        (∀ i j, gram w v i j = 0) ∧ ∀ i, v i * e = 0) :
    Completion e f := by
  intro w norm l r a b c h
  have left : ∀ i, e * w i = w i := by intro i; fin_cases i; exact l; exact r
  obtain ⟨v,hv,free,ve⟩ := copies w left
    (by intro i; fin_cases i; exact a; exact b) (by intro i; fin_cases i; exact c; exact h)
  obtain ⟨d,hd,eq⟩ := right_kernel
    ((IsSelfAdjoint.star_mul_self (w 0)).add (IsSelfAdjoint.star_mul_self (w 1)))
    ((norm_add_le _ _).trans (by rw [CStarRing.norm_star_mul_self,
      CStarRing.norm_star_mul_self]; nlinarith))
  exact ⟨v,factor e w d,hv,free,ve,factor_right he ee w left d,factor_gram he ee w left hd eq⟩

end Calculus

section Rays

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

def ray (e u : A) := (1/2 : ℝ) • (star (e+u) * (e+u))
def J (μ : A → ℝ) (e u : A) := (μ (ray e u) - μ (ray e (-u))) / 2

theorem ray_proj {e u : A} (he : star e = e) (ee : e*e=e)
    (le : e*u=u) (re : u*e=0) (unit : u * star u = e) :
    star (ray e u) = ray e u ∧ ray e u * ray e u = ray e u ∧
    ray e u * ray e (-u) = 0 ∧ ray e u - ray e (-u) = u + star u := by
  have er : e * star u = 0 := by simpa [he] using congrArg star re
  have sr : star u * e = star u := by simpa [he] using congrArg star le
  have val : (e+u) * star (e+u) = e+e := by
    simp only [star_add,he,mul_add,add_mul,ee,re,er,unit,zero_add,add_zero]
  have ort : (e+u) * star (e + -u) = 0 := by
    simp [star_add,he,mul_add,add_mul,ee,re,er,unit]
  refine ⟨by simp [ray,star_smul], ?_, ?_, ?_⟩
  · unfold ray
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc (star (e+u)),← mul_assoc (e+u),
      val,add_mul, mul_add e,ee,le,mul_add,← two_smul ℝ,smul_smul]
    norm_num
  · unfold ray
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc (star (e+u)),← mul_assoc (e+u),ort]
    simp
  · simp only [ray,star_add,star_neg,he,mul_add,add_mul,ee,le,sr,neg_mul,mul_neg,
      neg_neg, ← smul_sub]
    rw [show e + star u + (u + star u * u) - (e + -star u + -(u + -(star u * u))) =
      (2:ℝ) • (u + star u) by rw [two_smul]; abel, smul_smul]
    norm_num

theorem gram_schmidt {e u v : A} {a b : ℝ}
    (ha : a^2 + b^2 = 1) (hb : b ≠ 0)
    (uu : u * star u = e) (vv : v * star v = e)
    (uv : u * star v = a • e) (vu : v * star u = a • e) :
    ∃ t : A, u * star t = 0 ∧ t * star t = e ∧ v = a • u + b • t := by
  let t := b⁻¹ • (v - a • u)
  have bt : b • t = v - a • u := smul_inv_smul₀ hb _
  refine ⟨t,?_,?_,by rw [bt]; abel⟩
  · simp [t,star_smul,mul_smul_comm,mul_sub,uv,uu]
  · apply (smul_right_inj hb).mp
    apply (smul_right_inj hb).mp
    have st : b • star t = star (v - a • u) := by
      simpa [star_smul] using congrArg star bt
    rw [← smul_mul_assoc,bt,← mul_smul_comm,st]
    simp only [star_sub,star_smul,star_trivial,sub_mul,mul_sub,smul_mul_assoc,
      mul_smul_comm,uu,vv,uv,vu,smul_smul]
    rw [show b*b = 1-a*a by nlinarith,sub_smul,one_smul]
    simp

end Rays

section Plane

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]

def signed (e x : A) := ray e x - ray e (-x)

/-- Scalar relation testing on the rays of a fixed frame.
The two members of each pair are given opposite coefficients. -/
def ScalarTest (μ : A → ℝ) (e : A) (H ε : ℝ) : Prop :=
  ∀ (x : Fin 2 → A), (∀ i, x i * e = 0) →
    (∀ i j, gram x x i j = if i = j then e else 0) →
    ∀ (I : Type) [Fintype I] (c a b : I → ℝ), (∀ i, a i ^ 2 + b i ^ 2 = 1) →
      (∑ i, c i • signed e (mix (a i) (b i) x)) = 0 →
      |∑ i, c i * (μ (ray e (mix (a i) (b i) x)) -
        μ (ray e (-mix (a i) (b i) x)))| ≤ H * ε * (2 * ∑ i, |c i|)

theorem plane_of_scalar {μ G : A → ℝ} {e : A} {H ε : ℝ}
    (he : star e = e) (ee : e * e = e)
    (left : ∀ u : A, u * star u = e → e * u = u)
    (values : ∀ u : A, u * e = 0 → u * star u = e → G u = 2 * J μ e u)
    (test : ScalarTest μ e H ε) : PlaneTest G e H ε := by
  intro x xe gramx a b ha hb unit
  let z := mix a b x
  have ze : z * e = 0 := by simp [z,mix,add_mul,smul_mul_assoc,xe]
  have zu : z * star z = e := mix_gram unit gramx
  have xu (i : Fin 2) : x i * star (x i) = e := by simpa [gram] using gramx i i
  have calcRay (u : A) (re : u * e = 0) (hu : u * star u = e) :
      signed e u = u + star u := (ray_proj he ee (left u hu) re hu).2.2.2
  have rel : signed e z - a • signed e (x 0) - b • signed e (x 1) = 0 := by
    rw [calcRay z ze zu,calcRay _ (xe 0) (xu 0),calcRay _ (xe 1) (xu 1)]
    simp only [z,mix,star_add,star_smul,star_trivial,smul_add]
    abel
  have h := test x xe gramx (Fin 3) ![1,-a,-b] ![a,1,0] ![b,0,1]
    (by intro i; fin_cases i <;> simp [unit])
  have m0 : mix 1 0 x = x 0 := by simp [mix]
  have m1 : mix 0 1 x = x 1 := by simp [mix]
  simp [Fin.sum_univ_succ,m0,m1,abs_of_nonneg ha,abs_of_nonneg hb] at h
  have hh := h (by unfold z at rel; simpa only [sub_eq_add_neg,add_assoc] using rel)
  rw [values _ ze zu, values _ (xe 0) (xu 0), values _ (xe 1) (xu 1)]
  unfold J
  rw [abs_le] at hh ⊢
  constructor <;> linarith

end Plane

section Geometry

theorem residual_direction {t : ℝ} {x y z u v w : ℝ}
    (p : x^2+y^2+z^2 = 1) (q : u^2+v^2+w^2 = 1)
    (angle_eq : x*u+y*v+z*w = angle) :
    ((x-t*u)/radius t)^2 + ((y-t*v)/radius t)^2 + ((z-t*w)/radius t)^2 = 1 := by
  have sqr : radius t ^ 2 = 1 + t^2 - 2 * angle * t := by
    apply Real.sq_sqrt
    nlinarith [angle_identity,sq_nonneg (t-angle)]
  rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_eq_iff (pow_ne_zero _ (radius_pos t).ne'),
    one_mul,sqr]
  linear_combination p + t^2*q - 2*t*angle_eq

/-- Coordinates in a meridian through the field, after signing the first axis. -/
theorem meridian {x r : ℝ} (hx : 0 ≤ x) (p : x^2 + r^2 = 1) :
    ∃ u v w : ℝ, u^2 + v^2 + w^2 = 1 ∧ x*u + r*v = angle ∧
      (x ≤ 1/2 → u = 0) ∧ (1/2 < x → u = angle ∧ v^2 + w^2 = (1/2)^2) := by
  have ha := angle_identity
  by_cases hr : r = 0
  · have hx1 : x = 1 := by nlinarith
    exact ⟨angle,1/2,0,by nlinarith,by rw [hx1,hr];ring,by intro h;linarith,fun _ => ⟨rfl,by ring⟩⟩
  have general (u : ℝ) (ok : (angle-x*u)^2 ≤ (1-u^2)*r^2) :
      ∃ v w : ℝ, u^2+v^2+w^2 = 1 ∧ x*u+r*v = angle := by
    let v := (angle-x*u)/r
    have hv : v^2 ≤ 1-u^2 := by
      unfold v
      rw [div_pow]
      exact (div_le_iff₀ (sq_pos_of_ne_zero hr)).mpr ok
    refine ⟨v,Real.sqrt (1-u^2-v^2),?_,?_⟩
    · rw [Real.sq_sqrt (by linarith)];ring
    · unfold v;field_simp
  by_cases low : x ≤ 1/2
  · obtain ⟨v,w,unit,dot⟩ := general 0 (by nlinarith)
    exact ⟨0,v,w,unit,dot,fun _ => rfl,by intro bad;linarith⟩
  have xmax : x ≤ 1 := by nlinarith [sq_nonneg r]
  have sq : angle^2 = 3/4 := by linarith
  have ok : (angle-x*angle)^2 ≤ (1-angle^2)*r^2 := by
    rw [show angle-x*angle = angle*(1-x) by ring,mul_pow,sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr xmax) (sub_nonneg.mpr (not_le.mp low).le)]
  obtain ⟨v,w,unit,dot⟩ := general angle ok
  exact ⟨angle,v,w,unit,dot,fun h => (low h).elim,fun _ => ⟨rfl,by nlinarith⟩⟩

end Geometry

section Correction

/-- A fixed linear correction drops out of every relation shared by the two signs. -/
theorem symmetrize {p q r p' q' r' x y z a b C : ℝ}
    (l : |p - a*q - b*r| ≤ C) (h : |p' - a*q' - b*r'| ≤ C)
    (lin : x = a*y + b*z) :
    |((p+p')/2-x) - a*((q+q')/2-y) - b*((r+r')/2-z)| ≤ C := by
  rw [abs_le] at l h ⊢
  rw [lin]
  constructor <;> linarith

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]

/-- Spectral witnesses for a completed pair. The three entries of the high
patch record the signed axis and the equatorial direction together with their
fixed-angle combination. -/
def Charts (I : Type*) (G : A → ℝ) (e : A) (H t ε : ℝ) : Prop :=
  ∃ g : I → ℝ, BddAbove (Set.range fun i => |g i|) ∧
    (∀ i, ∃ j z lo hi axis equator,
      g lo = 0 ∧ |g axis| ≤ 24 * ε ∧ g equator = 0 ∧
      |g hi - angle * g axis - 1/2 * g equator| ≤ (1+angle+1/2)*H*ε ∧
      |g z - g lo - g hi| ≤ ε ∧
      |g i - t * g z - radius t * g j| ≤ (1+t+radius t)*H*ε) ∧
    ∀ w b : A, w * e = 0 → b * e = 0 → w * star b = 0 →
      (w+b)*star (w+b) = e → (w-b)*star (w-b) = e →
      ∃ (p : I) (j ν : ℕ → ℝ) (x y : ℝ),
        (∀ n, |j n - ν n| ≤ 24 * ε) ∧
        HasSum (fun n => weight n * j n) x ∧ HasSum (fun n => weight n * ν n) y ∧
        G w = 2 * ‖w‖ * x ∧ g p = (G (w+b)/2 + G (w-b)/2)/2 - ‖w‖ * y

theorem center_of_charts {I : Type*} {G : A → ℝ} {e : A} {H t ε : ℝ}
    (ht : 0 ≤ t) (hr : radius t < 1) (charts : Charts I G e H t ε) :
    CenterTest G e (axial H t) ε := by
  obtain ⟨g,bd,step,series⟩ := charts
  intro w b hw hb free plus minus
  obtain ⟨p,j,ν,x,y,hd,hj,hν,bin,eq⟩ := series w b hw hb free plus minus
  apply midpoint (norm_nonneg w) bin (digit_bound hj hν hd)
  rw [← eq]
  apply axial_bound ht hr g bd _ p
  intro i
  obtain ⟨r,z,lo,hi,a,u,hlo,ha,hu,hhi,join,rel⟩ := step i
  exact ⟨r,g z,g lo,g hi,hlo,high_anchor ha hu hhi,join,rel⟩

end Correction

section ShortRows

theorem rank_three {n : ℕ} (hn : 15 ≤ n) : n / 2 ≤ 3 * (n / 5) := by omega
theorem rank_four {n : ℕ} (hn : 5 ≤ n) : n / 2 ≤ 4 * (n / 5) := by omega

theorem three_value_charge {x y z u v r : ℝ}
    (hx : |x-u| ≤ 2*r) (hy : |y-v| ≤ 2*r) (hz : |z-(u+v)| ≤ 2*r) :
    |z-x-y| ≤ 6*r := by
  rw [abs_le] at hx hy hz ⊢
  constructor <;> linarith

theorem real_single {c d r z x y u v a b l : ℝ}
    (split : |z - u - v| ≤ 6*41*r)
    (common : |v - x - y| ≤ 6*c*r)
    (first : |x-a| ≤ 2*c*r) (second : |y-b| ≤ 2*c*r)
    (base : |u-l| ≤ 2*d*r) :
    |z - (l+a+b)| ≤ B1 true c d * r := by
  rw [abs_le] at split common first second base ⊢
  simp only [B1,if_true]
  constructor <;> linarith

theorem three_columns {B R r x y z xy xyz a b c : ℝ}
    (first : |x-a| ≤ B*r) (second : |y-b| ≤ B*r) (third : |z-c| ≤ B*r)
    (join : |xy-x-y| ≤ 6*R*r) (finish : |xyz-xy-z| ≤ 6*R*r) :
    |xyz - (a+b+c)| ≤ Bl B R * r := by
  rw [abs_le] at first second third join finish ⊢
  unfold Bl
  constructor <;> linarith

end ShortRows

theorem complexU_costs :
    B1 false 3177 9375 = 6354 ∧ Bl 6354 21173 = 273138 ∧ Br 6907 = 113185.6997 ∧
    E 2 273138 3177 = 285862 ∧
    E 1 (Br 6907) 3177 = 62954.84985 ∧
    E 3 (Br 6907) 3177 = 188864.54955 ∧
    E 4 (Br 6907) 3177 = 251819.39940 := by
  norm_num [B1,Bl,Br,E]

theorem complexB_costs :
    B1 false 371 616 = 742 ∧ Bl 742 3019 = 38454 ∧ Br 517 = 8472.1307 ∧
    E 2 38454 371 = 39954 ∧
    E 1 (Br 517) 371 = 4986.06535 ∧
    E 3 (Br 517) 371 = 14958.19605 ∧
    E 4 (Br 517) 371 = 19944.26140 := by
  norm_num [B1,Bl,Br,E]

theorem realU_costs :
    B1 true 3177 9375 = 50766 ∧ Bl 50766 21173 = 406374 ∧ Br 7497 = 122854.0887 ∧
    E 2 406374 9375 = 443890 ∧
    E 1 (Br 7497) 9375 = 80185.04435 ∧
    E 3 (Br 7497) 9375 = 240555.13305 ∧
    E 4 (Br 7497) 9375 = 320740.17740 := by
  norm_num [B1,Bl,Br,E]

theorem realB_costs :
    B1 true 371 616 = 5188 ∧ Bl 5188 3019 = 51792 ∧ Br 550 = 9012.9050 ∧
    E 2 51792 616 = 54272 ∧
    E 1 (Br 550) 616 = 5746.45250 ∧
    E 3 (Br 550) 616 = 17239.35750 ∧
    E 4 (Br 550) 616 = 22985.81000 := by
  norm_num [B1,Bl,Br,E]

end EMG.OrthogonalRows
