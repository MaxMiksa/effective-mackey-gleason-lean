import EffectiveMackeyGleason.Poles
import EffectiveMackeyGleason.SharedEnvelope

/-! A local pole estimate using only comparisons across a shared line. -/
noncomputable section
namespace EMG.SharedLine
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
  {S ξ B ρ : ℝ}

structure Cap (P : Plane X) (p : X) (g : X → ℝ) (S ξ ρ : ℝ) : Prop where
  shared : difference (Frame P.L) g S
  equator : ∀ e d, P.L p e = 0 → P.L p d = 0 → g e - g d ≤ S/2
  complement : ∀ x y e, Frame P.L x e y → P.L p e = 0 → g p + g e ≤ g x + g y + S
  upper : ∀ x, 1-P.L p x < ρ → g x ≤ g p + 2*ξ
  radius_pos : 0 < ρ

theorem Cap.bottom (h : Cap P p g S ξ ρ) (x d : X)
    (hx : P.L p x < ρ) (hd : P.L p d = 0) :
    g d - 3*S/2 - 2*ξ ≤ g x := by
  obtain ⟨e,y,he,hf,hy⟩ := meridian P p x
  linarith [h.equator d e hd he,h.complement _ _ _ hf he,h.upper y (by linarith)]

theorem Cap.slide (h : Cap P p g S ξ ρ) (x : X) (a β : ℝ) {t u : ℝ}
    (i : t ∈ Set.Icc 0 1) (j : u ∈ Set.Icc 0 1) (hc : 0 ≤ cos β)
    (hs : t < ρ) (ht : (1-t)*u = t*(1-u)*cos β^2) :
    g (P.pol p x u (a+β)) ≤ g (P.pol p x t a) + 5*S/2 + 2*ξ := by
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

  have height : P.L p z < ρ := by
    have l := P.parseval hf p
    have k := P.parseval hn p
    rw [P.height _ _ _ _ i] at k
    linarith [(P.range p y).1]
  linarith [(abs_le.mp (h.shared _ _ _ _ _ hf hn)).2,h.bottom z e height he]

theorem Cap.step (h : Cap P p g S ξ ρ) (x d : X) (hd : P.L p d = 0)
    (small : 3*P.L p x < ρ)
    (hp : 0 < P.L p x) (hs : P.L p x < 1/12) :
    ∃ y, 0 < P.L p y ∧ P.L p y < 6*P.L p x ∧
      g x - g d ≤ (g y - g d)/2 + 13*S/4 + 2*ξ := by
  obtain ⟨u,β,hu,hl,hc,ht,ho⟩ := predecessor hp hs
  have i : u ∈ Set.Icc 0 1 := ⟨hu.le,by linarith⟩
  have s₁ := h.slide x (-β) β i (P.range p x) hc (by linarith) ht
  have s₂ := h.slide x β (-β) i (P.range p x) (by rwa [cos_neg]) (by linarith) (by rwa [cos_neg])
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
  linarith [(abs_le.mp (h.shared _ _ _ _ _ hn (perm hf))).2, h.equator e d he hd]


def scale (ρ : ℝ) (k : ℕ) : ℝ := min ρ 1 * (1/6)^k / 12

theorem scale_pos (hρ : 0 < ρ) (k : ℕ) : 0 < scale ρ k := by
  unfold scale
  positivity

theorem scale_bound (hρ : 0 < ρ) (k : ℕ) :
    scale ρ k ≤ 1/12 ∧ 3*scale ρ k ≤ ρ := by
  have h : min ρ 1 * ((1:ℝ)/6)^k ≤ min ρ 1 :=
    mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  unfold scale
  constructor <;> linarith [min_le_left ρ 1,min_le_right ρ 1]

theorem Cap.low (h : Cap P p g S ξ ρ) (hr : 0 ≤ S) (hx : 0 ≤ ξ)
    (hb : ∀ x, |g x| ≤ B) (k : ℕ) (x d : X) (hd : P.L p d = 0)
    (hs : P.L p x < scale ρ k) :
    g x - g d ≤ 13*S/2 + 4*ξ + 2*B*(1/2)^k := by
  induction k generalizing x with
  | zero => rw [pow_zero]; linarith [abs_le.mp (hb x),abs_le.mp (hb d)]
  | succ k ih =>
    have hk : scale ρ (k+1) = scale ρ k / 6 := by unfold scale; rw [pow_succ]; ring
    obtain ⟨a,b⟩ := scale_bound h.radius_pos (k+1)
    rcases (P.range p x).1.eq_or_lt with heq|hlt
    · have hB := (abs_nonneg _).trans (hb x)
      linarith [h.equator x d heq.symm hd,show 0 ≤ 2*B*(1/2)^(k+1) by positivity]
    obtain ⟨y,hy,hl,he⟩ := h.step x d hd (by linarith) hlt (by linarith)
    rw [pow_succ]
    linarith [ih y (by linarith)]

theorem pole (hd : difference (Frame P.L) f S) (hr : 0 ≤ S) (hx : 0 ≤ ξ)
    (hb : ∀ x, |f x| ≤ B) (hρ : 0 < ρ)
    (hm : ∀ x, 1-P.L p x < ρ → f x ≤ f p + 2*ξ)
    (k : ℕ) (y : X) (hy : 1-P.L p y < scale ρ k) :
    f p - 15*S - 10*ξ - 4*B*(1/2)^k ≤ f y := by
  obtain ⟨U,hp,hu,he⟩ := rotate P p
  let g := fun x => (f x + f (U x))/2
  have move : ∀ {x y z}, Frame P.L x y z → Frame P.L (U x) (U y) (U z) := by
    intros x y z h
    simpa only [Frame,hu] using h
  have inv : ∀ x, P.L p (U x) = P.L p x := fun x => by
    simpa only [hp] using hu p x
  have sh : difference (Frame P.L) g S := by
    intro x y z w n i j
    unfold g
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (hd _ _ _ _ _ i j),
      abs_le.mp (hd _ _ _ _ _ (move i) (move j))]
  have gp : g p = f p := by unfold g; rw [hp]; ring
  have h : Cap P p g S ξ ρ := by
    refine ⟨sh,?_,?_,?_,hρ⟩
    · intro e d i j
      unfold g
      linarith [(abs_le.mp (hd _ _ _ _ _ (he e i) (he d j))).2]
    · intro x z e i j
      have t := he e j
      have u := he (U e) ((inv e).trans j)
      have eq : U (U e) = e := by
        apply (P.unit _ _).mp
        have a := P.parseval t (U (U e))
        rw [P.symm _ (U e),u.1,u.2.2] at a
        linarith
      have ge : g (U e) = g e := by unfold g; rw [eq,add_comm]
      linarith [(abs_le.mp (sh _ _ _ _ _ (perm t) (perm (perm i)))).2]
    · intro x i
      rw [gp]
      unfold g
      linarith [hm x i,hm (U x) (by rwa [inv])]
  have bg : ∀ x, |g x| ≤ B := by
    intro x
    unfold g
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (hb x),abs_le.mp (hb (U x))]
  obtain ⟨e,x,i,j,l⟩ := meridian P p y
  have low := h.low hr hx bg k x e i (by linarith)
  have last : 2*g y ≤ f y + (f p + 2*ξ) := by
    unfold g
    linarith [hm (U y) (by rw [inv]; linarith [(scale_bound hρ k).2])]
  linarith [h.complement _ _ _ j i]

end EMG.SharedLine
