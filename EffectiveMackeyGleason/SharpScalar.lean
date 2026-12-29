import EffectiveMackeyGleason.ScalarFit
import EffectiveMackeyGleason.Poles
import EffectiveMackeyGleason.Charges


noncomputable section
namespace EMG.SharpScalar

open Poles Real

theorem predecessor {t : ℝ} (ht : 0 < t) (hs : t < 1/12) :
    ∃ u β : ℝ, 0 < u ∧ u < 3*t ∧ 0 ≤ cos β ∧
      (1-u)*t = u*(1-t)*cos β^2 ∧ u+(1-u)*cos (2*β) = 0 := by
  let F := fun u : ℝ => 2*(1-u)^2*t - u*(1-2*u)*(1-t)
  have he : F (3*t) = t*(9*t-1) := by unfold F; ring
  have h₁ : F (3*t) < 0 := by rw [he]; exact mul_neg_of_pos_of_neg ht (by linarith)
  have h₀ : 0 < F 0 := by unfold F; linarith
  obtain ⟨u,hu,h⟩ := intermediate_value_Icc' (show 0 ≤ 3*t by linarith)
    (show ContinuousOn F _ by unfold F; fun_prop) (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h₁.le,h₀.le⟩)
  have hu₀ : 0 < u := hu.1.lt_of_ne (by intro heq; rw [← heq] at h; linarith)
  have hu₁ := hu.2.lt_of_ne (by intro heq; rw [heq] at h; linarith)
  have hd : 0 < 2*(1-u) := by linarith
  have hdu : 0 < 1-u := by linarith
  let v := (1-2*u)/(2*(1-u))
  have hv : 0 ≤ v := div_nonneg (by linarith) hd.le
  have hv' : √v ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    (div_le_iff₀ hd).mpr (by linarith)⟩
  refine ⟨u, arccos (√v), hu₀, hu₁, ?_⟩
  rw [cos_two_mul, cos_arccos (by linarith [sqrt_nonneg v]) hv', sq_sqrt hv]
  refine ⟨sqrt_nonneg _, ?_, ?_⟩
  · unfold F at h
    unfold v
    field_simp
    nlinarith
  · unfold v
    field_simp
    ring


variable {X : Type*} [MetricSpace X] {P : Plane X} {p : X} {f g : X → ℝ}
  {M S ξ B : ℝ}

def Shared (P : Plane X) (f : X → ℝ) (S : ℝ) : Prop :=
  ∀ x y z w n, Frame P.L x y n → Frame P.L z w n → |f x + f y - (f z + f w)| ≤ S

structure Profile (P : Plane X) (p : X) (g : X → ℝ) (M S ξ : ℝ) : Prop where
  frame : Bound P g S
  shared : Shared P g S
  upper : ∀ x, g x ≤ M
  equator : ∀ e, P.L p e = 0 → g e ≤ -M/2 + (S+ξ)/2

theorem Profile.bottom (h : Profile P p g M S ξ) (x : X) :
    -M/2 - 3*S/2 - ξ/2 ≤ g x := by
  obtain ⟨e,y,he,hf,_⟩ := meridian P p x
  linarith [(abs_le.mp (h.frame _ _ _ hf)).1, h.equator e he, h.upper y]

theorem Profile.slide (h : Profile P p g M S ξ) (x : X) (a β : ℝ) {t u : ℝ}
    (i : t ∈ Set.Icc 0 1) (j : u ∈ Set.Icc 0 1) (hc : 0 ≤ cos β)
    (ht : (1-t)*u = t*(1-u)*cos β^2) :
    g (P.pol p x u (a+β)) ≤ g (P.pol p x t a) + 3*S + ξ := by
  let e := P.pol p x 0 (a+π/2)
  let y := P.pol p x u (a+β)
  have hz : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have he : P.L p e = 0 := P.height _ _ _ _ hz
  have ho : P.L (P.pol p x t a) e = 0 := by
    unfold e
    rw [P.law _ _ _ _ _ _ i hz, add_sub_cancel_left, cos_pi_div_two, sqrt_zero]
    ring
  obtain ⟨n,hn⟩ := P.complete ho
  have hy : P.L y n = 0 := by
    have hq := P.parseval hn y
    unfold y e at hq
    rw [P.symm _ (P.pol p x t a), P.law _ _ _ _ _ _ i j, add_sub_cancel_left,
      P.symm _ (P.pol p x 0 _), P.law _ _ _ _ _ _ hz j,
      show a+β-(a+π/2) = β-π/2 by ring, cos_sub_pi_div_two, sqrt_zero, zero_mul,
      zero_add, sub_zero, sqrt_one, one_mul] at hq
    unfold y
    linarith [tangent_sum i j hc ht]
  obtain ⟨z,hz'⟩ := P.complete hy
  have hf : Frame P.L y z n := ⟨hz'.2.1,hy,(P.symm _ _).trans hz'.2.2⟩
  linarith [(abs_le.mp (h.shared _ _ _ _ _ hf hn)).2,h.bottom z,h.equator e he]

theorem Profile.step (h : Profile P p g M S ξ) (x : X)
    (hp : 0 < P.L p x) (hs : P.L p x < 1/12) :
    ∃ y, 0 < P.L p y ∧ P.L p y < 6*P.L p x ∧
      g x + M/2 ≤ (g y + M/2)/2 + 15*S/4 + 5*ξ/4 := by
  obtain ⟨u,β,hu,hl,hc,ht,ho⟩ := predecessor hp hs
  have i : u ∈ Set.Icc 0 1 := ⟨hu.le,by linarith⟩
  have s₁ := h.slide x (-β) β i (P.range p x) hc ht
  have s₂ := h.slide x β (-β) i (P.range p x) (by rwa [cos_neg]) (by rwa [cos_neg])
  rw [neg_add_cancel, P.start] at s₁
  rw [add_neg_cancel, P.start] at s₂
  have orth : P.L (P.pol p x u (-β)) (P.pol p x u β) = 0 := by
    rw [P.law _ _ _ _ _ _ i i, show β- -β = 2*β by ring,
      mul_self_sqrt hu.le, mul_self_sqrt (by linarith : 0 ≤ 1-u), ho, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨n,hn⟩ := P.complete orth
  obtain ⟨e,y,he,hf,hy⟩ := meridian P p n
  have hz := P.parseval hn p
  rw [P.height _ _ _ _ i,P.height _ _ _ _ i] at hz
  refine ⟨y,by linarith,by linarith,?_⟩
  linarith [(abs_le.mp (h.shared _ _ _ _ _ hn (perm hf))).2, h.equator e he]

def radius (k : ℕ) : ℝ := (1/6 : ℝ)^k / 12

theorem Profile.low (h : Profile P p g M S ξ) (hr : 0 ≤ S) (hx : 0 ≤ ξ)
    (hb : M ≤ B) (k : ℕ) (x : X) (hp : 0 < P.L p x) (hs : P.L p x < radius k) :
    g x + M/2 ≤ 15*S/2 + 5*ξ/2 + 3*B*(1/2)^k/2 := by
  induction k generalizing x with
  | zero => rw [pow_zero]; linarith [h.upper x]
  | succ k ih =>
    have hk : radius (k+1) = radius k / 6 := by unfold radius; rw [pow_succ]; ring
    have hrk : radius k ≤ 1/12 := by
      unfold radius
      linarith [pow_le_one₀ (n := k) (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num : (1:ℝ)/6 ≤ 1)]
    obtain ⟨y,hy,hl,he⟩ := h.step x hp (by linarith)
    rw [pow_succ]
    linarith [ih y hy (by linarith)]


theorem pole (hf : Bound P f S) (hd : Shared P f S) (hr : 0 ≤ S) (hx : 0 ≤ ξ)
    (hb : M ≤ B) (hb' : 0 ≤ B) (hm : ∀ x, f x ≤ M) (ht : M-ξ ≤ f p)
    (k : ℕ) (y : X) (hy : 1-P.L p y < radius k) :
    M - 18*S - 6*ξ - 3*B*(1/2)^k ≤ f y := by
  obtain ⟨U,_,hu,he⟩ := rotate P p
  let g := fun x => (f x + f (U x))/2
  have move : ∀ {x y z}, Frame P.L x y z → Frame P.L (U x) (U y) (U z) := by
    intros x y z h
    simpa only [Frame,hu] using h
  have h : Profile P p g M S ξ := by
    constructor
    · intro x y z i
      unfold g
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp (hf _ _ _ i),abs_le.mp (hf _ _ _ (move i))]
    · intro x y z w n i j
      unfold g
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp (hd _ _ _ _ _ i j),
        abs_le.mp (hd _ _ _ _ _ (move i) (move j))]
    · intro x
      unfold g
      linarith [hm x, hm (U x)]
    · intro e i
      unfold g
      linarith [(abs_le.mp (hf _ _ _ (he e i))).2]
  obtain ⟨e,x,i,j,l⟩ := meridian P p y
  have low : g x + M/2 ≤ 15*S/2 + 5*ξ/2 + 3*B*(1/2)^k/2 := by
    rcases (P.range p x).1.eq_or_lt with heq|hlt
    · linarith [h.equator x heq.symm, show 0 ≤ 3*B*(1/2)^k by positivity]
    · exact h.low hr hx hb k x hlt (by linarith)
  have first := (abs_le.mp (h.frame _ _ _ j)).1
  have last : 2*g y ≤ f y + M := by unfold g; linarith [hm (U y)]
  linarith [h.equator e i]


section Motion

variable {Y : Type*} [MetricSpace Y] {T : Y → Y → Y → Prop} {h : Y → ℝ} {R : ℝ}

def Frames (T : Y → Y → Y → Prop) (h : Y → ℝ) (R : ℝ) : Prop :=
  ∀ x y z, T x y z → |h x + h y + h z| ≤ R

def Pairs (T : Y → Y → Y → Prop) (h : Y → ℝ) (R : ℝ) : Prop :=
  ∀ x y z w n, T x y n → T z w n → |h x + h y - (h z + h w)| ≤ R

structure Geometry (P : Plane X) (T : Y → Y → Y → Prop) : Prop where
  slice : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ a b : Y, dist a b < r →
    ∃ (ι : X → Y) (p y : X), ι p = a ∧ ι y = b ∧ 1-P.L p y < radius k ∧
      ∀ x y z, Frame P.L x y z → T (ι x) (ι y) (ι z)
  move : ∀ a b : Y, ∃ V : Y → Y, V a = b ∧ (∀ y, dist y (V y) ≤ dist a b) ∧
    ∀ x y z, T x y z → T (V x) (V y) (V z)

omit [MetricSpace Y] in
theorem centered {m : Y → ℝ} {e c : ℝ}
    (join : ∀ x y z, T x y z → |m x + m y + m z - c| ≤ 2*e)
    (pair : ∀ z, ∃ d : ℝ, ∀ x y, T x y z → |m x + m y - d| ≤ e) :
    Frames T (fun x => m x - c/3) (2*e) ∧ Pairs T (fun x => m x - c/3) (2*e) := by
  constructor
  · intro x y z i
    convert join x y z i using 2
    ring
  · intro x y u v z i j
    obtain ⟨d,hd⟩ := pair z
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (hd x y i),abs_le.mp (hd u v j)]

theorem oscillation (G : Geometry P T) (hf : Frames T h R) (hd : Pairs T h R)
    (hr : 0 ≤ R) (hb : ∀ y, |h y| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ ∀ x y : Y, dist x y < s → |h x - h y| ≤ 36*R + δ := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < δ/(3*(6*|B|+1)) by positivity) (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨r,hr',hs⟩ := G.slice k
  obtain ⟨n,hn⟩ := exists_nat_gt (6*|B|/δ)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let s := r/n
  have pos : 0 < s := div_pos hr' hn'
  have one : ∀ x y : Y, dist x y < s → h x - h y ≤ 36*R + δ := by
    intro x y hxy
    obtain ⟨V,hV,hv,hm⟩ := G.move x y
    let d := fun a => h a - h (V a)
    have db : ∀ a, d a ≤ 2*|B| := by
      intro a
      unfold d
      linarith [abs_le.mp (hb a),abs_le.mp (hb (V a)),le_abs_self B]
    let M := sSup (Set.range d)
    have bdd : BddAbove (Set.range d) := ⟨_,Set.forall_mem_range.mpr db⟩
    have mx : ∀ a, d a ≤ M := fun a => le_csSup bdd ⟨a,rfl⟩
    have ne : (Set.range d).Nonempty := ⟨_,x,rfl⟩
    have mb : M ≤ 2*|B| := csSup_le ne (Set.forall_mem_range.mpr db)
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_lt_csSup ne
      (show M-δ/18 < sSup (Set.range d) by change M-δ/18 < M; linarith)
    have step : ∀ i : ℕ, dist a (V^[i] a) ≤ i*s := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply', Nat.cast_succ]
        exact (dist_triangle _ (V^[i] a) _).trans (by linarith [hv (V^[i] a)])
    have near : ∀ i ∈ Finset.range n, M - 36*R - 2*δ/3 ≤ d (V^[i] a) := by
      intro i hi
      have hi' : (i:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hi
      have hns : (n:ℝ)*s = r := by unfold s; field_simp
      obtain ⟨ι,p,y',hp,hy,hcap,ht⟩ := hs a (V^[i] a)
        ((step i).trans_lt ((mul_lt_mul_of_pos_right hi' pos).trans_eq hns))
      have bound : Bound P (d ∘ ι) (2*R) := by
        intro u v w j
        simp only [Function.comp_apply,d]
        apply abs_le.mpr
        constructor <;> linarith [abs_le.mp (hf _ _ _ (ht _ _ _ j)),
          abs_le.mp (hf _ _ _ (hm _ _ _ (ht _ _ _ j)))]
      have shared : Shared P (d ∘ ι) (2*R) := by
        intro u v w z b j l
        simp only [Function.comp_apply,d]
        apply abs_le.mpr
        constructor <;> linarith [abs_le.mp (hd _ _ _ _ _ (ht _ _ _ j) (ht _ _ _ l)),
          abs_le.mp (hd _ _ _ _ _ (hm _ _ _ (ht _ _ _ j)) (hm _ _ _ (ht _ _ _ l)))]
      have cap := pole bound shared (by positivity) (show 0 ≤ δ/18 by positivity)
        mb (by positivity) (fun z => mx (ι z)) (by simpa only [Function.comp_apply,hp] using ha.le)
        k y' hcap
      rw [Function.comp_apply,hy] at cap
      linarith [(lt_div_iff₀ (by positivity : 0 < 3*(6*|B|+1))).mp hk,
        show 0 ≤ ((1:ℝ)/2)^k by positivity]
    have sum := Finset.sum_le_sum near
    have tel : (∑ i ∈ Finset.range n, d (V^[i] a)) = h a - h (V^[n] a) := by
      simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,d] using
        Finset.sum_range_sub' (fun i => h (V^[i] a)) n
    rw [tel, Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
    have hm' : M ≤ 36*R+δ := by
      apply le_of_mul_le_mul_left _ hn'
      linarith [abs_le.mp (hb a),abs_le.mp (hb (V^[n] a)),le_abs_self B,(div_lt_iff₀ hδ).mp hn]
    simpa only [d,hV] using (mx x).trans hm'
  refine ⟨s,pos,fun x y hxy => abs_le.mpr ⟨?_,one x y hxy⟩⟩
  linarith [one y x (by rwa [dist_comm])]


variable [MeasurableSpace Y] [BorelSpace Y]

theorem envelope {s : ℝ} (hs : 0 < s) (hb : ∀ y, |h y| ≤ B) :
    ∃ u : Y → ℝ, Measurable u ∧
      (∀ x y, dist x y < s → h y ≤ u x) ∧
      ∀ x c, (∀ y, dist x y < s → h y ≤ c) → u x ≤ c := by
  let A := fun x => h '' Metric.ball x s
  have ne : ∀ x, (A x).Nonempty := fun x => ⟨_,x,Metric.mem_ball_self hs,rfl⟩
  have bd : ∀ x, BddAbove (A x) := by
    intro x
    refine ⟨B,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact (abs_le.mp (hb y)).2
  let u := fun x => sSup (A x)
  have up : ∀ x y, dist x y < s → h y ≤ u x := by
    intro x y i
    exact le_csSup (bd x) ⟨y,Metric.mem_ball.mpr (by rwa [dist_comm]),rfl⟩
  refine ⟨u,LowerSemicontinuous.measurable ?_,up,?_⟩
  · apply lowerSemicontinuous_iff_isOpen_preimage.mpr
    intro c
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,hl⟩ := exists_lt_of_lt_csSup (ne x) hx
    exact ⟨Metric.ball y s,fun z hz => hl.trans_le (up z y (Metric.mem_ball.mp hz)),
      Metric.isOpen_ball,Metric.mem_ball.mpr (by rw [dist_comm]; exact Metric.mem_ball.mp hy)⟩
  · intro x c hc
    apply csSup_le (ne x)
    rintro _ ⟨y,i,rfl⟩
    exact hc y (by rw [dist_comm]; exact Metric.mem_ball.mp i)

theorem midpoint (G : Geometry P T) (cyc : ∀ x y z, T x y z → T y z x)
    (hf : Frames T h R) (hd : Pairs T h R) (hr : 0 ≤ R) (hb : ∀ y, |h y| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : Y → ℝ, Measurable m ∧ (∀ y, |m y| ≤ B) ∧
      Frames T m (19*R+δ) ∧ ∀ y, |h y - m y| ≤ 18*R+δ := by
  obtain ⟨s,hs,ho⟩ := oscillation G hf hd hr hb (show 0 < 2*δ by positivity)
  have pos : 0 < s/2 := by positivity
  obtain ⟨u,mu,hu,lu⟩ := envelope pos hb
  obtain ⟨v,mv,hv,lv⟩ := envelope (h := fun y => -h y) (B := B) pos
    (fun y => by simpa using hb y)
  have wide : ∀ x, u x + v x ≤ 36*R+2*δ := by
    intro x
    rw [← le_sub_iff_add_le]
    apply lu
    intro y hy
    rw [le_sub_comm]
    apply lv
    intro z hz
    linarith [(abs_le.mp (ho y z (by linarith [dist_triangle y x z,dist_comm y x]))).2]
  have upper : ∀ x y z, T x y z → u x - v y - v z ≤ R := by
    intro x y z i
    rw [sub_le_iff_le_add,sub_le_iff_le_add]
    apply lu
    intro a ha
    obtain ⟨V,rfl,hm,ht⟩ := G.move x a
    linarith [(abs_le.mp (hf _ _ _ (ht _ _ _ i))).2,
      hv y _ ((hm y).trans_lt ha), hv z _ ((hm z).trans_lt ha)]
  have lower : ∀ x y z, T x y z → v x - u y - u z ≤ R := by
    intro x y z i
    rw [sub_le_iff_le_add,sub_le_iff_le_add]
    apply lv
    intro a ha
    obtain ⟨V,rfl,hm,ht⟩ := G.move x a
    linarith [(abs_le.mp (hf _ _ _ (ht _ _ _ i))).1,
      hu y _ ((hm y).trans_lt ha), hu z _ ((hm z).trans_lt ha)]
  refine ⟨fun x => (u x - v x)/2,(mu.sub mv).div_const _,?_,?_,?_⟩
  · intro x
    have ub := lu x B (fun y _ => (abs_le.mp (hb y)).2)
    have vb := lv x B (fun y _ => by linarith [abs_le.mp (hb y)])
    apply abs_le.mpr
    constructor <;> linarith [hu x x (by simpa using pos),hv x x (by simpa using pos)]
  · intro x y z i
    have j := cyc _ _ _ i
    have k := cyc _ _ _ j
    apply abs_le.mpr
    constructor
    · linarith [lower _ _ _ i,lower _ _ _ j,lower _ _ _ k,wide x,wide y,wide z]
    · linarith [upper _ _ _ i,upper _ _ _ j,upper _ _ _ k,wide x,wide y,wide z]
  · intro x
    apply abs_le.mpr
    constructor <;> linarith [hu x x (by simpa using pos),hv x x (by simpa using pos),wide x]

end Motion

theorem pi_bound : π < 22/7 := by
  by_contra! h
  have hs := (abs_le.mp (Real.sin_bound (show |(22/7:ℝ)/24| ≤ 1 by rw [abs_of_pos (by positivity)]; norm_num))).1
  rw [abs_of_pos (by positivity)] at hs
  have hl := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ (22/7)/24 by linarith) (show π/24 ≤ π/2 by linarith)
    (show (22/7:ℝ)/24 ≤ π/24 by linarith)
  have hc := Real.cos_two_mul (π/24)
  have hd := Real.cos_two_mul (π/12)
  rw [show 2*(π/24) = π/12 by ring] at hc
  rw [show 2*(π/12) = π/6 by ring,Real.cos_pi_div_six] at hd
  have hp := Real.cos_nonneg_of_mem_Icc (show π/12 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith)
  have lower : 0.965925 ≤ cos (π/12) := by
    have sq : 1.732050 ≤ √(3:ℝ) := by
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg (3:ℝ)]
    nlinarith
  have lower' : 0.13054 ≤ sin (π/24) := by linarith
  nlinarith [sin_sq_add_cos_sq (π/24)]

theorem haar_variance : π^2/20 + π/5 - 1 < (0.35:ℝ)^2 := by
  nlinarith [pi_bound,pi_pos]


open MeasureTheory

theorem haar_difference {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D F : Ω → ℝ} {R : ℝ}
    (hs : Integrable (fun w => (D w - 1)^2) μ)
    (hv : (∫ w, (D w - 1)^2 ∂μ) = π^2/20 + π/5 - 1)
    (hi : Integrable (fun w => (D w - 1)*F w) μ)
    (hb : ∀ w, |F w| ≤ R) (hr : 0 ≤ R) :
    |∫ w, (D w - 1)*F w ∂μ| ≤ 0.35*R := by
  have cmp : ∀ w, |(D w - 1)*F w| ≤
      (10*R/7)*(D w - 1)^2 + (0.35/2)*R := by
    intro w
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (hb w) (abs_nonneg _)).trans
    have h := mul_nonneg hr (sq_nonneg (|D w - 1| - 0.35))
    rw [sub_sq, sq_abs] at h
    linarith
  apply (abs_integral_le_integral_abs).trans
  apply (integral_mono hi.abs ((hs.const_mul (10*R/7)).add (integrable_const ((0.35/2)*R))) cmp).trans
  simp only [Pi.add_apply]
  rw [integral_add (hs.const_mul _) (integrable_const _), integral_const_mul, hv, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  linarith [mul_le_mul_of_nonneg_left haar_variance.le hr]

section Relations

variable {Y E : Type*} [AddCommGroup E] [Module ℝ E] {A : Y → E} {h : Y → ℝ}
    {b R e : ℝ} {I : Type*} [Fintype I]

def Relation (A : Y → E) (h : Y → ℝ) (r : ℝ) : Prop :=
  ∀ (x : I → Y) (c : I → ℝ), (∑ i, c i • A (x i)) = 0 →
    |∑ i, c i * h (x i)| ≤ r * ∑ i, |c i|

theorem relation_of_fit (L : E →ₗ[ℝ] ℝ) (bound : ∀ y, |h y - L (A y)| ≤ R) :
    Relation (I := I) A h R := by
  intro x c hx
  have hl := congrArg L hx
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hl
  calc
    _ = |∑ i, c i * (h (x i) - L (A (x i)))| := by
      simp only [mul_sub,Finset.sum_sub_distrib,hl,sub_zero]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, R * |c i| := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,mul_comm R]
      exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem subtract (L : E →ₗ[ℝ] ℝ) (s : Relation (I := I) A h R) :
    Relation (I := I) A (fun x => h x - L (A x)) R := by
  intro x c hx
  have hl := congrArg L hx
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hl
  simp only [mul_sub,Finset.sum_sub_distrib,hl,sub_zero]
  exact s x c hx

variable [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {T : Y → Y → Y → Prop}

/-- Marginal decomposition on a bounded Borel test. The two normalized
frame averages are kept separate from the centered Haar term. -/
def Marginals (T : Y → Y → Y → Prop) (A : Y → E) (v : ℝ) : Prop :=
  ∀ (m : Y → ℝ) (B R : ℝ), Measurable m → (∀ y, |m y| ≤ B) → Frames T m R →
    ∃ (L : E →ₗ[ℝ] ℝ) (a d z : Y → ℝ), ∀ y,
      m y - L (A y) = a y - 2*d y + z y ∧
      |a y| ≤ R ∧ |d y| ≤ R ∧ |z y| ≤ v*R

omit [MetricSpace Y] [BorelSpace Y] in
theorem borel_fit (law : Marginals T A b) (hm : Measurable h)
    (hb : ∀ y, |h y| ≤ B) (hf : Frames T h R) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ y, |h y - L (A y)| ≤ (3+b)*R := by
  obtain ⟨L,a,d,z,hL⟩ := law h B R hm hb hf
  refine ⟨L,fun y => ?_⟩
  obtain ⟨eq,ha,hd,hz⟩ := hL y
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp ha,abs_le.mp hd,abs_le.mp hz]

omit [MetricSpace Y] [BorelSpace Y] in
theorem S_borel (law : Marginals T A b) (hm : Measurable h)
    (hb : ∀ y, |h y| ≤ B) (hf : Frames T h (2*e)) :
    Relation (I := I) A h (2*(3+b)*e) := by
  obtain ⟨L,hl⟩ := borel_fit law hm hb hf
  exact relation_of_fit L (fun y => by convert hl y using 1; ring)

theorem S_unrestricted (law : Marginals T A b) (G : Geometry P T)
    (cyc : ∀ x y z, T x y z → T y z x)
    (hf : Frames T h (2*e)) (hd : Pairs T h (2*e)) (he : 0 ≤ e)
    (hb : ∀ y, |h y| ≤ B) :
    Relation (I := I) A h (2*(18+19*(3+b))*e) := by
  intro x c hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := (4+b)*(∑ i, |c i|)
  let δ := ε/(|C|+1)
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm,bm,fm,dm⟩ := midpoint G cyc hf hd (by positivity) hb pos
  obtain ⟨L,hl⟩ := borel_fit law hm bm fm
  have fit : ∀ y, |h y - L (A y)| ≤ 18*(2*e)+δ+(3+b)*(19*(2*e)+δ) := by
    intro y
    exact (abs_sub_le _ (m y) _).trans (add_le_add (dm y) (hl y))
  apply (relation_of_fit L fit x c hx).trans
  have cost : δ*C ≤ ε := by
    have id : δ*(|C|+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (le_abs_self C) pos.le]
  unfold C at cost
  linarith

theorem scalar_constants :
    (2*(18+19*(3+0)):ℝ) = 150 ∧ (2*(18+19*(3+0.35)):ℝ) = 163.3 ∧
    (2*(3+0):ℝ) = 6 ∧ (2*(3+0.35):ℝ) = 6.7 := by norm_num

end Relations

section Integration

variable {Y E Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] {T : Y → Y → Y → Prop}
  {A : Y → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure Y} {W : E →ₗ[ℝ] Y → ℝ} {m : Y → ℝ} {R : ℝ}

/-- A parametrization by a probability space; its columns need not be independent. -/
structure Sample (T : Y → Y → Y → Prop) (Ω : Type*) [MeasurableSpace Ω] where
  x : Ω → Y
  y : Ω → Y
  z : Ω → Y
  mx : Measurable x
  my : Measurable y
  mz : Measurable z
  frame : ∀ w, T (x w) (y w) (z w)

def Sample.test (F : Sample T Ω) (m : Y → ℝ) (w : Ω) :=
  m (F.x w) + m (F.y w) + m (F.z w)

def Sample.mean (F : Sample T Ω) (μ : Measure Ω) (m : Y → ℝ) :=
  ∫ w, F.test m w ∂μ

theorem Sample.integrable (F : Sample T Ω) (hm : Measurable m) (hf : Frames T m R) :
    Integrable (F.test m) μ := by
  have meas : Measurable (F.test m) :=
    ((hm.comp F.mx).add (hm.comp F.my)).add (hm.comp F.mz)
  exact Integrable.mono' (integrable_const R) meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hf _ _ _ (F.frame w))

theorem Sample.bound (F : Sample T Ω) (hm : Measurable m) (hf : Frames T m R) :
    |F.mean μ m| ≤ R := by
  apply abs_integral_le_integral_abs.trans
  have i : Integrable (F.test m) μ := F.integrable hm hf
  apply (integral_mono i.abs (integrable_const R) (fun w => hf _ _ _ (F.frame w))).trans
  simp [Measure.real]

def moment (ν : Measure Y) (W : E →ₗ[ℝ] Y → ℝ) (m : Y → ℝ) (p : E) :=
  ∫ y, W p y * m y ∂ν

def kernel (i : ∀ p, Integrable (fun y => W p y * m y) ν) : E →ₗ[ℝ] ℝ where
  toFun := moment ν W m
  map_add' := by
    intro p q
    simp only [moment,map_add,Pi.add_apply,add_mul,integral_add (i p) (i q)]
  map_smul' := by
    intro r p
    simp only [moment,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,integral_const_mul]

def Moments (ν : Measure Y) (W : E →ₗ[ℝ] Y → ℝ) : Prop :=
  ∀ (m : Y → ℝ) (B : ℝ), Measurable m → (∀ y, |m y| ≤ B) →
    ∀ p, Integrable (fun y => W p y * m y) ν

/-- The equatorial contribution cancels before estimating either average. -/
theorem complex_marginals (int : Moments ν W)
    (U V : Y → Sample T Ω) (L : Y → (Y → ℝ) → ℝ)
    (axis : ∀ (m : Y → ℝ) (B : ℝ), Measurable m → (∀ y, |m y| ≤ B) →
      ∀ x, (U x).mean μ m = m x + 2*L x m)
    (beta : ∀ (m : Y → ℝ) (B : ℝ), Measurable m → (∀ y, |m y| ≤ B) →
      ∀ x, (V x).mean μ m = L x m + 6*moment ν W m (A x)) :
    Marginals T A 0 := by
  intro m B R hm hb hf
  refine ⟨(12:ℝ) • kernel (int m B hm hb),fun x => (U x).mean μ m,
    fun x => (V x).mean μ m,fun _ => 0,fun x => ?_⟩
  refine ⟨?_,(U x).bound hm hf,(V x).bound hm hf,by simp⟩
  change m x - 12*moment ν W m (A x) = _
  dsimp only
  rw [axis m B hm hb,beta m B hm hb]
  ring

/-- Off-diagonal second moment after symmetrizing the three coordinates. -/
theorem density_variance {D : Ω → ℝ} (hi : Integrable D μ)
    (hs : Integrable (fun w => D w ^ 2) μ) (mass : (∫ w, D w ∂μ) = 1)
    (second : (∫ w, D w ^ 2 ∂μ) = (π/2)^2*(3*(1/15)+6*(2/(15*π)))) :
    Integrable (fun w => (D w - 1)^2) μ ∧
    (∫ w, (D w - 1)^2 ∂μ) = π^2/20 + π/5 - 1 := by
  have eq : (fun w => (D w - 1)^2) = fun w => D w ^ 2 - 2*D w + 1 := by
    funext w; ring
  rw [eq]
  have j : Integrable (fun w => D w^2 - 2*D w) μ := hs.sub (hi.const_mul 2)
  refine ⟨j.add (integrable_const 1),?_⟩
  rw [integral_add j (integrable_const _),integral_sub hs (hi.const_mul _),
    integral_const_mul,second,mass,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hp := Real.pi_pos
  field_simp
  ring

structure Density (μ : Measure Ω) (D : Ω → ℝ) : Prop where
  first : Integrable D μ
  square : Integrable (fun w => D w^2) μ
  mass : (∫ w, D w ∂μ) = 1
  moment₂ : (∫ w, D w^2 ∂μ) = (π/2)^2*(3*(1/15)+6*(2/(15*π)))

theorem Density.center {D : Ω → ℝ} (d : Density μ D) (F : Sample T Ω)
    (hm : Measurable m) (hf : Frames T m R) :
    |(∫ w, D w * F.test m w ∂μ) - F.mean μ m| ≤ 0.35*R := by
  have i : Integrable (F.test m) μ := F.integrable hm hf
  have j : Integrable (fun w => D w * F.test m w) μ := by
    apply Integrable.mono' (d.first.abs.mul_const R)
      (d.first.aestronglyMeasurable.mul i.aestronglyMeasurable)
    filter_upwards with w
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _ _ _ (F.frame w)) (abs_nonneg _)
  obtain ⟨s,v⟩ := density_variance d.first d.square d.mass d.moment₂
  have hr : 0 ≤ R := by
    exact (abs_nonneg (F.mean μ m)).trans (F.bound hm hf)
  unfold Sample.mean
  rw [← integral_sub j i]
  simp_rw [← sub_one_mul]
  exact haar_difference s v (by simpa only [sub_one_mul] using j.sub i)
    (fun w => hf _ _ _ (F.frame w)) hr

theorem real_marginals (int : Moments ν W) (tr : E →ₗ[ℝ] ℝ) (unit : ∀ x, tr (A x) = 1)
    (U V : Y → Sample T Ω) (F : Sample T Ω) (D : Y → Ω → ℝ) (law : ∀ x, Density μ (D x))
    (L G : Y → (Y → ℝ) → ℝ)
    (axis : ∀ (m : Y → ℝ) (B : ℝ), Measurable m → (∀ y, |m y| ≤ B) →
      ∀ x, (U x).mean μ m = m x + 2*L x m)
    (beta : ∀ (m : Y → ℝ) (B : ℝ), Measurable m → (∀ y, |m y| ≤ B) →
      ∀ x, 2*(V x).mean μ m = 2*L x m + 6*moment ν W m (A x) + 3*G x m)
    (dirichlet : ∀ (m : Y → ℝ) (B : ℝ), Measurable m → (∀ y, |m y| ≤ B) →
      ∀ x, (∫ w, D x w * F.test m w ∂μ) =
        (3/2)*((∫ y, m y ∂ν)-moment ν W m (A x)) + 3*G x m) :
    Marginals T A 0.35 := by
  intro m B R hm hb hf
  let C := F.mean μ m - (3/2)*(∫ y, m y ∂ν)
  refine ⟨(15/2:ℝ) • kernel (int m B hm hb) + C • tr,fun x => (U x).mean μ m,
    fun x => (V x).mean μ m,fun x => (∫ w, D x w * F.test m w ∂μ) - F.mean μ m,
    fun x => ⟨?_,(U x).bound hm hf,(V x).bound hm hf,(law x).center F hm hf⟩⟩
  change m x - (15/2*moment ν W m (A x) + C*tr (A x)) = _
  dsimp only
  rw [unit,axis m B hm hb,beta m B hm hb,dirichlet m B hm hb]
  unfold C
  ring

end Integration


section Projection

variable {Y E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
  {A : Y → E} {h : Y → ℝ} {R b c e : ℝ}

theorem restore (tr : E →ₗ[ℝ] ℝ) (unit : ∀ y, tr (A y) = 1)
    (s : Relation (I := I) A (fun y => h y - c/3) R) :
    Relation (I := I) A h R := by
  have hs := subtract ((-(c/3)) • tr) s
  simpa only [LinearMap.smul_apply,smul_eq_mul,unit,mul_one,sub_neg_eq_add,
    sub_add_cancel] using hs

theorem projection_frames {T : Y → Y → Y → Prop} {d : Y → ℝ}
    (join : ∀ x y z, T x y z → |h x + h y - d z| ≤ e)
    (comp : ∀ z, |d z + h z - c| ≤ e) :
    Frames T (fun y => h y - c/3) (2*e) ∧ Pairs T (fun y => h y - c/3) (2*e) := by
  constructor
  · intro x y z i
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (join x y z i),abs_le.mp (comp z)]
  · intro x y u v z i j
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (join x y z i),abs_le.mp (join u v z j)]

variable [MeasurableSpace Y] {T : Y → Y → Y → Prop} {d : Y → ℝ}

theorem projection_borel (law : Marginals T A b)
    (tr : E →ₗ[ℝ] ℝ) (unit : ∀ y, tr (A y) = 1)
    (join : ∀ x y z, T x y z → |h x + h y - d z| ≤ e)
    (comp : ∀ z, |d z + h z - c| ≤ e)
    (hm : Measurable h) (hb : ∀ y, |h y| ≤ B) :
    Relation (I := I) A h (2*(3+b)*e) := by
  apply restore (c := c) tr unit
  apply S_borel law (hm.sub measurable_const) _ (projection_frames join comp).1
    (B := B + |c/3|)
  exact fun y => (abs_sub _ _).trans (add_le_add (hb y) le_rfl)

variable [MetricSpace Y] [BorelSpace Y]

theorem projection_unrestricted (law : Marginals T A b) (G : Geometry P T)
    (cyc : ∀ x y z, T x y z → T y z x)
    (tr : E →ₗ[ℝ] ℝ) (unit : ∀ y, tr (A y) = 1)
    (join : ∀ x y z, T x y z → |h x + h y - d z| ≤ e)
    (comp : ∀ z, |d z + h z - c| ≤ e)
    (he : 0 ≤ e) (hb : ∀ y, |h y| ≤ B) :
    Relation (I := I) A h (2*(18+19*(3+b))*e) := by
  apply restore (c := c) tr unit
  obtain ⟨hf,hd⟩ := projection_frames join comp
  apply S_unrestricted law G cyc hf hd he (B := B + |c/3|)
  exact fun y => (abs_sub _ _).trans (add_le_add (hb y) le_rfl)

end Projection

theorem dirichlet_density {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v w : Ω → ℝ}
    (mass : (∫ x, (π/2)*(u x+v x+w x) ∂μ) = 1)
    (i : Integrable (fun x => (π/2)*(u x+v x+w x)) μ)
    (sq : ∀ a ∈ ({u,v,w} : Set (Ω → ℝ)),
      Integrable (fun x => a x ^ 2) μ ∧ (∫ x, a x ^ 2 ∂μ) = 1/15)
    (cross : ∀ a b, (a = u ∧ b = v) ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = u) →
      Integrable (fun x => a x*b x) μ ∧ (∫ x, a x*b x ∂μ) = 2/(15*π)) :
    Density μ (fun x => (π/2)*(u x+v x+w x)) := by
  obtain ⟨iu,hu⟩ := sq u (by simp)
  obtain ⟨iv,hv⟩ := sq v (by simp)
  obtain ⟨iw,hw⟩ := sq w (by simp)
  obtain ⟨ij,hj⟩ := cross u v (by simp)
  obtain ⟨ik,hk⟩ := cross v w (by simp)
  obtain ⟨il,hl⟩ := cross w u (by simp)
  have eq : (fun x => ((π/2)*(u x+v x+w x))^2) =
      fun x => (π/2)^2*((u x^2+v x^2+w x^2)+2*(u x*v x+v x*w x+w x*u x)) := by
    funext x; ring
  have a : Integrable (fun x => u x^2+v x^2) μ := iu.add iv
  have b : Integrable (fun x => u x^2+v x^2+w x^2) μ := a.add iw
  have c : Integrable (fun x => u x*v x+v x*w x) μ := ij.add ik
  have d : Integrable (fun x => u x*v x+v x*w x+w x*u x) μ := c.add il
  refine ⟨i,?_,mass,?_⟩
  · rw [eq]; exact (b.add (d.const_mul 2)).const_mul _
  · rw [eq,integral_const_mul,integral_add b (d.const_mul _),integral_const_mul,
      integral_add a iw,integral_add iu iv,integral_add c il,integral_add ij ik,
      hu,hv,hw,hj,hk,hl]
    ring

end EMG.SharpScalar
