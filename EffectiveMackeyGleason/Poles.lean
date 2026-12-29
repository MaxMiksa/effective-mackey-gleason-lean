import EffectiveMackeyGleason.Constants

noncomputable section
namespace EMG.Poles
open Real Constants

variable {X : Type*} [MetricSpace X]

def Frame (L : X → X → ℝ) (x y z : X) : Prop :=
  L x y = 0 ∧ L x z = 0 ∧ L y z = 0

/-- Squared overlaps and polar coordinates on the real projective plane.
The initial meridian may be chosen through any given ray. -/
structure Plane (X : Type*) [MetricSpace X] where
  L : X → X → ℝ
  symm : ∀ x y, L x y = L y x
  unit : ∀ x y, L x y = 1 ↔ x = y
  range : ∀ x y, L x y ∈ Set.Icc (0:ℝ) 1
  cont : Continuous (Function.uncurry L)
  parseval : ∀ {x y z}, Frame L x y z → ∀ p, L p x + L p y + L p z = 1
  complete : ∀ {x y}, L x y = 0 → ∃ z, Frame L x y z
  pol : X → X → ℝ → ℝ → X
  start : ∀ p x, pol p x (L p x) 0 = x
  cover : ∀ p x y, ∃ θ : ℝ, |θ| ≤ π ∧ pol p x (L p y) θ = y
  height : ∀ p x t θ, t ∈ Set.Icc (0:ℝ) 1 → L p (pol p x t θ) = t
  law : ∀ p x t u a b, t ∈ Set.Icc (0:ℝ) 1 → u ∈ Set.Icc (0:ℝ) 1 →
    L (pol p x t a) (pol p x u b) =
      (√t * √u + √(1-t) * √(1-u) * cos (b-a))^2

variable {P : Plane X} {f : X → ℝ} {M R γ : ℝ}

def Bound (P : Plane X) (f : X → ℝ) (R : ℝ) : Prop :=
  ∀ x y z, Frame P.L x y z → |f x + f y + f z| ≤ R

theorem perm {x y z : X} (h : Frame P.L x y z) : Frame P.L y z x :=
  ⟨h.2.2, (P.symm _ _).trans h.1, (P.symm _ _).trans h.2.1⟩

theorem normal (P : Plane X) (p x : X) : ∃ e, P.L p e = 0 ∧ P.L x e = 0 := by
  refine ⟨P.pol p x 0 (π/2), P.height _ _ _ _ (by simp), ?_⟩
  calc
    _ = P.L (P.pol p x (P.L p x) 0) (P.pol p x 0 (π/2)) := by rw [P.start]
    _ = 0 := by rw [P.law _ _ _ _ _ _ (P.range _ _) (by simp)]; simp

theorem meridian (P : Plane X) (p x : X) :
    ∃ e y, P.L p e = 0 ∧ Frame P.L x e y ∧ P.L p y = 1 - P.L p x := by
  obtain ⟨e,h,k⟩ := normal P p x
  obtain ⟨y,b⟩ := P.complete k
  exact ⟨e,y,h,b,by linarith [P.parseval b p]⟩

theorem rotate (P : Plane X) (p : X) :
    ∃ U : X → X, U p = p ∧ (∀ x y, P.L (U x) (U y) = P.L x y) ∧
      ∀ x, P.L p x = 0 → Frame P.L x (U x) p := by
  choose θ _ ht using P.cover p p
  refine ⟨fun x => P.pol p p (P.L p x) (θ x + π/2), ?_, ?_, ?_⟩
  · exact ((P.unit _ _).mp ((P.height _ _ _ _ (P.range p p)).trans ((P.unit _ _).2 rfl))).symm
  · intro x y
    rw [P.law _ _ _ _ _ _ (P.range _ _) (P.range _ _), add_sub_add_right_eq_sub]
    exact ((P.law p p _ _ (θ x) (θ y) (P.range p x) (P.range p y)).symm.trans
      (by rw [ht,ht]))
  · intro x hx
    refine ⟨?_,(P.symm _ _).trans hx, (P.symm _ _).trans
      ((P.height _ _ _ _ (P.range _ _)).trans hx)⟩
    conv_lhs => arg 2; rw [← ht x]
    rw [P.law _ _ _ _ _ _ (P.range _ _) (P.range _ _), hx]
    simp

theorem prescribed (P : Plane X) (p : X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    ∃ x y z, Frame P.L x y z ∧ P.L p x = a ∧ P.L p y = b ∧ P.L p z = 1-(a+b) := by
  have i : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,by linarith⟩
  have j : b ∈ Set.Icc (0:ℝ) 1 := ⟨hb,by linarith⟩
  have h : √a * √b ≤ √(1-a) * √(1-b) := by
    rw [← sqrt_mul ha, ← sqrt_mul (by linarith : 0 ≤ 1-a)]
    exact sqrt_le_sqrt (by linarith)
  obtain ⟨c,hc,he⟩ : ∃ c ∈ Set.Icc (-1:ℝ) 1, √(1-a) * √(1-b) * c = -(√a * √b) := by
    apply intermediate_value_Icc (f := fun c => √(1-a) * √(1-b) * c)
      (by norm_num) (by fun_prop)
    constructor <;> linarith [show 0 ≤ √a * √b by positivity]
  obtain ⟨θ,_,rfl⟩ := surjOn_cos hc
  have ort : P.L (P.pol p p a 0) (P.pol p p b θ) = 0 := by
    rw [P.law _ _ _ _ _ _ i j, sub_zero, he]; ring
  obtain ⟨z,hz⟩ := P.complete ort
  refine ⟨_,_,z,hz,P.height _ _ _ _ i,P.height _ _ _ _ j,?_⟩
  linarith [P.parseval hz p, P.height p p a 0 i, P.height p p b θ j]

structure Polar (P : Plane X) (p : X) (g : X → ℝ) (M R : ℝ) : Prop where
  frame : Bound P g R
  upper : ∀ x, g x ≤ M
  top : M - R ≤ g p
  eq : ∀ e, P.L p e = 0 → -M/2-R/2 ≤ g e ∧ g e ≤ -M/2+R

variable {p : X} {g : X → ℝ}

theorem bottom (h : Polar P p g M R) (x : X) : -M/2 - 2*R ≤ g x := by
  obtain ⟨e,y,he,b,_⟩ := meridian P p x
  linarith [(abs_le.mp (h.frame _ _ _ b)).1,(h.eq e he).2,h.upper y]

theorem tangent_sum {t u β : ℝ} (i : t ∈ Set.Icc (0:ℝ) 1)
    (j : u ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ cos β)
    (ht : (1-t)*u = t*(1-u)*cos β^2) :
    (√t * √u + √(1-t) * √(1-u) * cos β)^2 + (√(1-u) * sin β)^2 = 1 := by
  have it := i.1
  have jt := j.1
  have ik := sub_nonneg.mpr i.2
  have jk := sub_nonneg.mpr j.2
  have e : √(1-t) * √u = √t * √(1-u) * cos β := by
    rw [← sqrt_mul ik, ← sqrt_mul it, ht, sqrt_mul (by positivity), sqrt_sq hc]
  have k := congrArg (fun z : ℝ => z^2) (sub_eq_zero.mpr e)
  dsimp only at k
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at k
  calc
    _ = (√t^2 + √(1-t)^2) * (√u^2 + √(1-u)^2*cos β^2) +
        √(1-u)^2*sin β^2 - (√(1-t) * √u - √t * √(1-u) * cos β)^2 := by ring
    _ = 1 := by
      rw [k,sq_sqrt it,sq_sqrt ik,sq_sqrt jt,sq_sqrt jk]
      linarith [congrArg (fun z : ℝ => (1-u)*z) (sin_sq_add_cos_sq β)]

theorem tangent (h : Polar P p g M R) (hr : 0 ≤ R) (x : X) (a β : ℝ)
    {t u : ℝ} (i : t ∈ Set.Icc (0:ℝ) 1) (j : u ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ cos β) (ht : (1-t)*u = t*(1-u)*cos β^2) :
    g (P.pol p x u (a+β)) ≤ g (P.pol p x t a) + 6*R := by
  let v := P.pol p x t a
  let w := P.pol p x u (a+β)
  let e := P.pol p x 0 (a+π/2)
  have he : P.L p e = 0 := P.height _ _ _ _ (by simp)
  have hv : P.L v e = 0 := by
    unfold v e
    rw [P.law _ _ _ _ _ _ i (by simp)]
    simp
  have sum : P.L w v + P.L w e = 1 := by
    rw [P.symm w v,P.symm w e]
    unfold v w e
    rw [P.law _ _ _ _ _ _ i j,P.law _ _ _ _ _ _ (by simp) j,
      add_sub_cancel_left,add_sub_add_left_eq_sub,cos_sub_pi_div_two]
    simpa using tangent_sum i j hc ht
  obtain ⟨n,b⟩ := P.complete hv
  obtain ⟨z,c⟩ := P.complete (show P.L w n = 0 by linarith [P.parseval b w])
  linarith [(abs_le.mp (h.frame _ _ _ b)).1, (abs_le.mp (h.frame _ _ _ c)).2,
    (h.eq e he).2,bottom h z]

theorem advance {t c : ℝ} (i : t ∈ Set.Icc (0:ℝ) 1) (hc : c^2 ≤ 1) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, (1-t)*u = t*(1-u)*c^2 ∧ u ≤ t := by
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (f := fun u => (1-t)*u - t*(1-u)*c^2)
    i.1 (by fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨by simpa using mul_nonneg i.1 (sq_nonneg c),
        by dsimp; linarith [mul_nonneg (mul_nonneg i.1 (sub_nonneg.mpr i.2)) (sub_nonneg.mpr hc)]⟩)
  exact ⟨u,⟨hu.1,hu.2.trans i.2⟩,sub_eq_zero.mp he,hu.2⟩

theorem drift {t u β : ℝ} (i : t ∈ Set.Icc (0:ℝ) 1) (j : u ∈ Set.Icc (0:ℝ) 1)
    (ht : (1-t)*u = t*(1-u)*cos β^2) (hs : β^2 ≤ 1/4) : t-u ≤ β^2 := by
  have h1 : |β| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
  have h2 := (abs_le.mp (cos_bound h1)).1
  rw [show |β|^4 = (β^2)^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]] at h2
  have h3 : 1 - cos β ≤ β^2 := by nlinarith [sq_nonneg β]
  have h4 : 1 - cos β^2 ≤ 2*β^2 := by nlinarith [sq_nonneg (1-cos β)]
  have h5 : t*(1-u) ≤ 1/4 + (t-u) := by
    nlinarith [sq_nonneg (t-1/2),sq_nonneg (u-1/2),mul_nonneg
      (sub_nonneg.mpr i.2) (show 0 ≤ t-u by
        linarith [mul_nonneg (mul_nonneg i.1 (sub_nonneg.mpr j.2))
          (show 0 ≤ 1-cos β^2 by linarith [sin_sq_add_cos_sq β,sq_nonneg (sin β)])])]
  have h6 : t-u ≤ (1/4+(t-u))*(2*β^2) := by
    linarith [mul_le_mul h5 h4
      (show 0 ≤ 1-cos β^2 by linarith [sin_sq_add_cos_sq β,sq_nonneg (sin β)])
      ((mul_nonneg i.1 (sub_nonneg.mpr j.2)).trans h5)]
  by_cases k : 0 ≤ t-u
  · linarith [mul_le_mul_of_nonneg_left hs k]
  · linarith [sq_nonneg β]


theorem adjust (h : Polar P p g M R) (hr : 0 ≤ R) (x : X) (a : ℝ)
    {t u : ℝ} (i : t ∈ Set.Icc (0:ℝ) 1) (j : u ∈ Set.Icc (0:ℝ) 1)
    (lt : t < 1) (le : u ≤ t) :
    g (P.pol p x u a) ≤ g (P.pol p x t a) + 12*R := by
  obtain ⟨c,hc,eq⟩ := intermediate_value_Icc
    (f := fun c : ℝ => t*(1-u)*c^4) (show (0:ℝ) ≤ 1 by norm_num) (by fun_prop)
    (show (1-t)*u ∈ Set.Icc _ _ from
      ⟨by simpa using mul_nonneg (sub_nonneg.mpr i.2) j.1, by dsimp; linarith⟩)
  dsimp only at eq
  obtain ⟨β,_,rfl⟩ := surjOn_cos (show c ∈ Set.Icc (-1:ℝ) 1 from
    ⟨by linarith [hc.1],hc.2⟩)
  obtain ⟨v,k,e,_⟩ := advance i (show cos β^2 ≤ 1 by
    linarith [sin_sq_add_cos_sq β,sq_nonneg (sin β)])
  have e' : (1-v)*u = v*(1-u)*cos (-β)^2 := by
    rw [cos_neg]
    apply mul_left_cancel₀ (sub_pos.mpr lt).ne'
    linarith only [congrArg (fun z : ℝ => (1-v)*z) eq,
      congrArg (fun z : ℝ => z*(1-u)*cos β^2) e]
  have a1 := tangent h hr x a β i k hc.1 e
  have a2 := tangent h hr x (a+β) (-β) k j (by rw [cos_neg]; exact hc.1) e'
  rw [add_neg_cancel_right] at a2
  linarith

theorem walk (h : Polar P p g M R) (hr : 0 ≤ R) (x : X) {β : ℝ}
    (hc : 0 ≤ cos β) (hs : β^2 ≤ 1/4) (n : ℕ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, t ≤ P.L p x ∧ P.L p x - n*β^2 ≤ t ∧
      g (P.pol p x t (n*β)) ≤ g x + n*(6*R) := by
  induction n with
  | zero => exact ⟨_,P.range p x,le_rfl,by simp,by simp [P.start]⟩
  | succ n ih =>
    obtain ⟨t,i,ht,lo,b⟩ := ih
    obtain ⟨u,j,e,le⟩ := advance i (show cos β^2 ≤ 1 by
      linarith [sin_sq_add_cos_sq β,sq_nonneg (sin β)])
    refine ⟨u,j,le.trans ht,?_,?_⟩
    · push_cast
      linarith [drift i j e hs]
    · rw [Nat.cast_succ,add_mul,one_mul]
      linarith [tangent h hr x (n*β) β i j hc e]

theorem compare (h : Polar P p g M R) (hr : 0 ≤ R) (hg : 0 < γ)
    (hu : γ ≤ 1/16) (x y : X) (gap : γ ≤ P.L p x - P.L p y) :
    g y ≤ g x + poleE γ R := by
  by_cases top : P.L p x = 1
  · have eq := (P.unit _ _).mp top
    rw [← eq]
    unfold poleE
    linarith [h.top,h.upper y,show 0 ≤ 6*π^2/γ*R by positivity]
  obtain ⟨θ,ht,ey⟩ := P.cover p x y
  let n := ⌈π^2/γ⌉₊ + 4
  have hn : (n:ℝ) = ↑⌈π^2/γ⌉₊ + 4 := by simp [n]
  have n4 : (4:ℝ) ≤ n := by linarith [Nat.cast_nonneg ⌈π^2/γ⌉₊ (α := ℝ)]
  have np : (0:ℝ) < n := by linarith
  let β := θ/(n:ℝ)
  have ne : (n:ℝ)*β = θ := mul_div_cancel₀ _ np.ne'
  have cost : (n:ℝ)*β^2 ≤ γ := by
    apply le_of_mul_le_mul_left _ np
    rw [← mul_assoc, ← sq, ← mul_pow, ne]
    have k := (div_le_iff₀ hg).mp (Nat.le_ceil (π^2/γ))
    linarith [sq_le_sq.mpr (ht.trans (le_abs_self _)),
      congrArg (fun z : ℝ => z*γ) hn]
  have hs : β^2 ≤ 1/4 := by nlinarith [sq_nonneg β]
  have hc : 0 ≤ cos β := by
    have hl := (abs_le.mp (cos_bound (show |β| ≤ 1 by
      rw [← sq_le_one_iff_abs_le_one]; linarith))).1
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs] at hl
    nlinarith [sq_nonneg β]
  obtain ⟨t,i,l,b,k⟩ := walk h hr x hc hs n
  rw [ne] at k
  have a := adjust h hr x θ i (P.range p y) (l.trans_lt
    (lt_of_le_of_ne (P.range _ _).2 top)) (by linarith)
  rw [ey] at a
  have up : (n:ℝ) ≤ π^2/γ + 5 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ π^2/γ by positivity)]
  unfold poleE
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right up hr]


theorem polar_cap (h : Polar P p g M R) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (hg : 0 < γ) (hu : γ ≤ 1/16) (x : X) (hx : 1-γ ≤ P.L p x) :
    M - (12*M*γ + 4*poleE γ R + 10*R) ≤ 2*g x - M := by
  let S := fun t => {v : ℝ | ∃ y, P.L p y = t ∧ g y = v}
  let V := fun t => sSup (S t)
  have up (t) : M ∈ upperBounds (S t) := by
    rintro _ ⟨y,_,rfl⟩
    exact h.upper y
  have ne (t) (i : t ∈ Set.Icc (0:ℝ) 1) : (S t).Nonempty :=
    ⟨_,_,P.height p x t 0 i,rfl⟩
  have val (y : X) : g y ≤ V (P.L p y) :=
    le_csSup ⟨M,up _⟩ (show g y ∈ S (P.L p y) from ⟨y,rfl,rfl⟩)
  have shift (y : X) (hy : γ ≤ P.L p y) : V (P.L p y-γ)-poleE γ R ≤ g y := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le (ne _ ⟨by linarith,by linarith [(P.range p y).2]⟩)
    rintro _ ⟨z,hz,rfl⟩
    exact compare h hr hg hu y z (by linarith)
  obtain ⟨e,y,he,b,hy⟩ := meridian P p x
  have low := low_latitude (V := V) hm hg hu hr (P.range p y).1
    (by linarith) (fun t i => csSup_le (ne t i) (up t)) (by
      intro a c ha hc hac
      obtain ⟨v,w,z,bz,hv,hw,hz⟩ := prescribed P p (hg.le.trans ha) (hg.le.trans hc) hac
      obtain ⟨d,u,hd,bu,hi⟩ := meridian P p z
      have vu := val u
      rw [hi,hz,sub_sub_cancel] at vu
      rw [← hv,← hw,← add_assoc _ (2*poleE γ R)]
      refine latitude_step (shift v (by linarith)) (shift w (by linarith)) ?_
        (abs_le.mp (h.frame _ _ _ bz)).2
      rw [hv,hw]
      linarith [(h.eq d hd).2,(abs_le.mp (h.frame _ _ _ bu)).1])
  exact high_latitude ((val y).trans low) (h.eq e he).2
    (abs_le.mp (h.frame _ _ _ b)).1 le_rfl

def Osc (f : X → ℝ) (x : X) (A : ℝ) : Prop :=
  ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ ∀ y ∈ s, ∀ z ∈ s, |f y - f z| ≤ A

theorem cap (hf : Bound P f R) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (hg : 0 < γ) (hu : γ ≤ 1/16) (upper : ∀ x, f x ≤ M) (top : M-R ≤ f p) :
    Osc f p (12*M*γ + 4*poleE γ R + 10*R) := by
  obtain ⟨U,fixed,iso,eq⟩ := rotate P p
  let g := fun x => (f x + f (U x))/2
  have h : Polar P p g M R := by
    constructor
    · intro x y z b
      have c : Frame P.L (U x) (U y) (U z) := by
        unfold Frame; simp only [iso]; exact b
      unfold g
      have a := abs_le.mp (hf _ _ _ b)
      have d := abs_le.mp (hf _ _ _ c)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro x; unfold g; linarith [upper x,upper (U x)]
    · unfold g; rw [fixed]; linarith
    · intro x hx
      have b := abs_le.mp (hf _ _ _ (eq x hx))
      unfold g
      constructor <;> linarith [upper p]
  refine ⟨{x | 1-γ < P.L p x},isOpen_lt continuous_const
    (P.cont.comp (continuous_const.prodMk continuous_id)),?_,?_⟩
  · change 1-γ < P.L p p
    rw [(P.unit _ _).2 rfl]; linarith
  · intro y hy z hz
    have a := polar_cap h hm hr hg hu y (le_of_lt hy)
    have b := polar_cap h hm hr hg hu z (le_of_lt hz)
    unfold g at a b
    exact abs_le.mpr ⟨by linarith [upper z,upper (U y)],by linarith [upper y,upper (U z)]⟩


variable [CompactSpace X]

theorem cap_inside (P : Plane X) {s : Set X} (hs : IsOpen s) (hp : p ∈ s) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∀ x, t < P.L p x → x ∈ s := by
  by_cases ne : sᶜ.Nonempty
  · have ct : Continuous (P.L p) := P.cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x,hx,k⟩ := hs.isClosed_compl.isCompact.exists_isMaxOn ne ct.continuousOn
    have lt : P.L p x < 1 := lt_of_le_of_ne (P.range _ _).2
      (fun e => hx ((P.unit _ _).mp e ▸ hp))
    refine ⟨(1+P.L p x)/2,⟨by linarith [(P.range p x).1],by linarith⟩,?_⟩
    intro y hy
    by_contra h
    have l : P.L p y ≤ P.L p x := k (show y ∈ sᶜ from h)
    linarith
  · exact ⟨1/2,by constructor <;> norm_num,fun x _ => by
      by_contra h
      exact ne ⟨x,h⟩⟩

omit [CompactSpace X] in
theorem pivot {q : X} (ort : P.L p q = 0) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ r, P.L p r = 1-t ∧ ∀ n, P.L q n = 0 → P.L r n = 0 → P.L p n = 0 := by
  have i : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have eq : P.pol q p 0 0 = p := by
    simpa [P.symm q p,ort] using P.start q p
  refine ⟨P.pol q p t 0,?_,?_⟩
  · conv_lhs => arg 2; rw [← eq]
    rw [P.law _ _ _ _ _ _ (by simp) i]
    simp [sq_sqrt (sub_nonneg.mpr i.2)]
  · intro n hn h
    obtain ⟨a,_,ha⟩ := P.cover q p n
    rw [hn] at ha
    rw [← ha,P.law _ _ _ _ _ _ i (by simp)] at h
    have nz := (sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
    simp [nz] at h
    rw [← eq,← ha,P.law _ _ _ _ _ _ (by simp) (by simp)]
    simp [h]

theorem transfer {q : X} {A : ℝ} (hf : Bound P f R) (osc : Osc f p A)
    (ort : P.L p q = 0) : Osc f q (2*A+4*R) := by
  obtain ⟨s,hs,hp,small⟩ := osc
  obtain ⟨t,ht,inside⟩ := cap_inside P hs hp
  let b := (1+t)/2
  have bt : b ∈ Set.Ioo (0:ℝ) 1 := by unfold b; constructor <;> linarith [ht.1,ht.2]
  obtain ⟨r,hr,key⟩ := pivot ort bt
  let good : Set (X × X) := {w | P.L w.1 w.2 ≠ 0 ∨ P.L r w.2 ≠ 0 ∨
    (P.L p w.1 + P.L p w.2 < 1-t ∧ P.L p r + P.L p w.2 < 1-t)}
  have ct (x) : Continuous (P.L x) := P.cont.comp (continuous_const.prodMk continuous_id)
  have op : IsOpen good := (isOpen_ne_fun P.cont continuous_const).union
    ((isOpen_ne_fun ((ct r).comp continuous_snd) continuous_const).union
      ((isOpen_lt (((ct p).comp continuous_fst).add ((ct p).comp continuous_snd))
        continuous_const).inter (isOpen_lt (continuous_const.add ((ct p).comp continuous_snd))
          continuous_const)))
  have incl : ({q} : Set X) ×ˢ (Set.univ : Set X) ⊆ good := by
    rintro ⟨y,n⟩ ⟨hy,_⟩
    change y = q at hy
    subst y
    simp only [good,Set.mem_setOf_eq]
    by_cases hn : P.L q n = 0
    · by_cases k : P.L r n = 0
      · right; right
        rw [key n hn k,ort,hr]
        unfold b
        constructor <;> linarith [ht.2]
      · exact Or.inr (Or.inl k)
    · exact Or.inl hn
  obtain ⟨u,v,ou,_,qu,vv,uv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ op incl
  have pair (y : X) (hy : y ∈ u) :
      ∃ a ∈ s, ∃ c ∈ s, |f y - f r + f a - f c| ≤ 2*R := by
    obtain ⟨n,yn,rn⟩ := normal P y r
    obtain ⟨a,fa⟩ := P.complete yn
    obtain ⟨c,fc⟩ := P.complete rn
    have k : (y,n) ∈ good := uv ⟨hy,vv (Set.mem_univ n)⟩
    simp [good,yn,rn] at k
    refine ⟨a,inside a (by linarith [P.parseval fa p]),
      c,inside c (by linarith [P.parseval fc p]),?_⟩
    have i := abs_le.mp (hf _ _ _ fa)
    have j := abs_le.mp (hf _ _ _ fc)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨u,ou,qu rfl,?_⟩
  intro y hy z hz
  obtain ⟨a,ha,c,hc,i⟩ := pair y hy
  obtain ⟨d,hd,e,he,j⟩ := pair z hz
  have k := small a ha d hd
  have l := small c hc e he
  simp only [abs_le] at i j k l ⊢
  constructor <;> linarith

theorem smooth {B : ℝ} (hf : Bound P f R) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (hg : 0 < γ) (hu : γ ≤ 1/16) (upper : ∀ x, f x ≤ M) (top : M-R ≤ f p)
    (hb : 0 ≤ B) (bound : ∀ x, |f x| ≤ B) :
    ∃ g : X → ℝ, Continuous g ∧ Bound P g (R+3*poleA M γ R) ∧
      ∀ x, |f x - g x| ≤ poleA M γ R := by
  have osc (x : X) : Osc f x (poleA M γ R) := by
    obtain ⟨e,i,j⟩ := normal P p x
    rw [← pole_transfer]
    exact transfer hf (transfer hf (cap hf hm hr hg hu upper top) i)
      ((P.symm _ _).trans j)
  unfold Osc at osc
  choose s op mem sm using osc
  obtain ⟨d,hd,ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ op
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  have ha : 0 ≤ poleA M γ R := by unfold poleA; positivity
  obtain ⟨e,c⟩ := envelope_spec (show 0 ≤ 2*B/d by positivity)
    (local_to_global hd ha hb bound (by
      intro x y h
      obtain ⟨i,k⟩ := ball x (Set.mem_univ x)
      exact sm i x (k (Metric.mem_ball_self hd)) y (k (by
        rw [Metric.mem_ball,dist_comm]; exact h))))
  refine ⟨_,c,fun x y z b => envelope_frame (hf _ _ _ b) (e x) (e y) (e z),?_⟩
  intro x
  have k := e x
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end EMG.Poles
