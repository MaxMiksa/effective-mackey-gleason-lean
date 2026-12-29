import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §V.2. Projection-level descent. The ternary relation records orthogonal
addition, including zero summands. No global orthogonality-preserving section
or attainment of the distance infimum is required. -/

namespace EMG.Quotient

noncomputable section

variable {P Q : Type*}

def Bounded (f : P → ℝ) : Prop := ∃ B : ℝ, ∀ p, |f p| ≤ B

def Near (f g : P → ℝ) (r : ℝ) : Prop := ∀ p, |f p - g p| ≤ r

def supNorm (f : P → ℝ) := ⨆ p, |f p|

theorem supNorm_le {f : P → ℝ} (p : P) {r : ℝ} (h : ∀ x, |f x| ≤ r) :
    supNorm f ≤ r := by
  letI : Nonempty P := ⟨p⟩
  exact ciSup_le h

theorem le_supNorm {f : P → ℝ} (h : Bounded f) (p : P) : |f p| ≤ supNorm f := by
  obtain ⟨B,hB⟩ := h
  exact le_ciSup (show BddAbove (Set.range fun x => |f x|) from
    ⟨B, by rintro _ ⟨x,rfl⟩; exact hB x⟩) p

theorem bounded_sub {f g : P → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun p => f p - g p) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  exact ⟨B+C, fun p => (abs_sub _ _).trans (add_le_add (hB p) (hC p))⟩

structure System (P : Type*) where
  zero : P
  sum : P → P → P → Prop
  empty : sum zero zero zero
  left : ∀ {p t}, sum zero p t → t = p
  right : ∀ {p t}, sum p zero t → t = p
  proper : ∀ {p q}, sum p q zero → p = zero
  dual : (P → ℝ) → Prop
  null : dual (fun _ => 0)
  vanishes : ∀ {l}, dual l → l zero = 0
  bounded : ∀ {l}, dual l → Bounded l
  add : ∀ {l k}, dual l → dual k → dual (fun p => l p + k p)
  sub : ∀ {l k}, dual l → dual k → dual (fun p => l p - k p)
  exactSum : ∀ {l p q t}, dual l → sum p q t → l t = l p + l q

def DefectLE (S : System P) (f : P → ℝ) (e : ℝ) :=
  ∀ ⦃p q t⦄, S.sum p q t → |f t - f p - f q| ≤ e

def errors (S : System P) (f : P → ℝ) : Set ℝ :=
  {a | ∃ p q t, S.sum p q t ∧ a = |f t - f p - f q|}

def defect (S : System P) (f : P → ℝ) := sSup (errors S f)

variable {S : System P} {f g : P → ℝ} {e r : ℝ}

theorem defect_le (h : DefectLE S f e) : defect S f ≤ e := by
  apply csSup_le
  · exact ⟨_,_,_,_,S.empty,rfl⟩
  · rintro _ ⟨_,_,_,hs,rfl⟩
    exact h hs

theorem defect_bound (S : System P) (hf : Bounded f) : DefectLE S f (defect S f) := by
  obtain ⟨B,hB⟩ := hf
  intro p q t hs
  apply le_csSup (s := errors S f) _ ⟨p,q,t,hs,rfl⟩
  refine ⟨B+B+B, ?_⟩
  rintro _ ⟨a,b,c,_,rfl⟩
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (hB c) (hB a))) (hB b))

theorem zero_error (h : DefectLE S f e) : |f S.zero| ≤ e := by
  simpa using h S.empty

theorem error_nonneg (h : DefectLE S f e) : 0 ≤ e :=
  (abs_nonneg _).trans (zero_error h)

/-- General restricted fitting problem: the test set can be the finite ranks. -/
structure Fits (P : Type*) where
  test : P → Prop
  point : ∃ p, test p
  cls : (P → ℝ) → Prop
  null : cls (fun _ => 0)
  bounded : ∀ {l}, cls l → Bounded l

def costs (A : Fits P) (f : P → ℝ) : Set ℝ :=
  {a | ∃ l, A.cls l ∧ ∀ p, A.test p → |f p - l p| ≤ a}

def distance (A : Fits P) (f : P → ℝ) := sInf (costs A f)

def full (S : System P) : Fits P :=
  ⟨fun _ => True, ⟨S.zero,trivial⟩, S.dual, S.null, S.bounded⟩

def distDual (S : System P) := distance (full S)

theorem costs_nonempty (A : Fits P) (hf : Bounded f) : (costs A f).Nonempty := by
  obtain ⟨B,hB⟩ := hf
  exact ⟨B,_,A.null,fun p _ => by simpa using hB p⟩

theorem costs_below (A : Fits P) (f : P → ℝ) : BddBelow (costs A f) := by
  obtain ⟨p,hp⟩ := A.point
  refine ⟨0, ?_⟩
  rintro a ⟨l,_,hl⟩
  exact (abs_nonneg _).trans (hl p hp)

theorem approx (A : Fits P) (hf : Bounded f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ l, A.cls l ∧ ∀ p, A.test p → |f p - l p| ≤ distance A f + ρ := by
  obtain ⟨a,⟨l,hl,ha⟩,hlt⟩ := exists_lt_of_csInf_lt (costs_nonempty A hf)
    (show distance A f < distance A f + ρ by exact lt_add_of_pos_right _ hρ)
  exact ⟨l,hl,fun p hp => (ha p hp).trans hlt.le⟩

theorem dist_le {l : P → ℝ} (hl : S.dual l) (h : Near f l r) : distDual S f ≤ r :=
  csInf_le (costs_below (full S) f) ⟨l,hl,fun p _ => h p⟩

theorem le_dist (hf : Bounded f)
    (h : ∀ l, S.dual l → ∀ a, Near f l a → r ≤ a) : r ≤ distDual S f := by
  apply le_csInf (costs_nonempty (full S) hf)
  rintro a ⟨l,hl,ha⟩
  exact h l hl a (fun p => ha p trivial)

/-- Projection lifting, dual splitting, and the tail-lift property of normals.
The latter asks only for one small value at a time, not a common section. -/
structure Extension (T : System P) (U : System Q) where
  π : P → Q
  zero : π T.zero = U.zero
  onto : Function.Surjective π
  mapSum : ∀ {p q t}, T.sum p q t → U.sum (π p) (π q) (π t)
  liftSum : ∀ {x y z}, U.sum x y z →
    ∃ p q t, T.sum p q t ∧ π p = x ∧ π q = y ∧ π t = z
  normal : (P → ℝ) → Prop
  null : normal (fun _ => 0)
  incl : ∀ {n}, normal n → T.dual n
  pullDual : ∀ {l}, U.dual l → T.dual (l ∘ π)
  split : ∀ {k}, T.dual k →
    ∃ n l, normal n ∧ U.dual l ∧ ∀ p, k p = n p + l (π p)
  tail : ∀ {n}, normal n → ∀ x δ, 0 < δ → ∃ p, π p = x ∧ |n p| ≤ δ

variable {T : System P} {U : System Q} (E : Extension T U) {v : Q → ℝ}

def pull (v : Q → ℝ) := v ∘ E.π

def normals : Fits P :=
  ⟨fun _ => True, ⟨T.zero,trivial⟩, E.normal, E.null, fun h => T.bounded (E.incl h)⟩

def finiteFits : Fits P :=
  ⟨fun p => E.π p = U.zero, ⟨T.zero,E.zero⟩, E.normal, E.null,
    fun h => T.bounded (E.incl h)⟩

theorem pull_bounded (hv : Bounded v) : Bounded (pull E v) := by
  obtain ⟨B,hB⟩ := hv
  exact ⟨B, fun p => hB (E.π p)⟩

theorem pull_norm (hv : Bounded v) : supNorm (pull E v) = supNorm v := by
  apply le_antisymm (supNorm_le T.zero (fun p => le_supNorm hv (E.π p)))
  apply supNorm_le U.zero
  intro x
  obtain ⟨p,rfl⟩ := E.onto x
  exact le_supNorm (pull_bounded E hv) p

theorem pull_defect_iff : DefectLE T (pull E v) e ↔ DefectLE U v e := by
  constructor
  · intro h x y z hs
    obtain ⟨p,q,t,ht,rfl,rfl,rfl⟩ := E.liftSum hs
    exact h ht
  · intro h p q t hs
    exact h (E.mapSum hs)

theorem pull_defect (v : Q → ℝ) : defect T (pull E v) = defect U v := by
  unfold defect
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨p,q,t,hs,ha⟩
    exact ⟨_,_,_,E.mapSum hs,ha⟩
  · rintro ⟨x,y,z,hs,ha⟩
    obtain ⟨p,q,t,ht,rfl,rfl,rfl⟩ := E.liftSum hs
    exact ⟨p,q,t,ht,ha⟩

theorem close_limit {a b : ℝ} (h : ∀ δ : ℝ, 0 < δ → a ≤ b + δ) : a ≤ b := by
  by_contra! hlt
  linarith [h ((a-b)/2) (by linarith)]

theorem tail_fit {n k : P → ℝ} {l : Q → ℝ} (hn : E.normal n)
    (hk : ∀ p, k p = n p + l (E.π p)) (h : Near (pull E v) k r) : Near v l r := by
  intro x
  apply close_limit
  intro δ hδ
  obtain ⟨p,rfl,hp⟩ := E.tail hn x δ hδ
  have hx : |v (E.π p) - k p| ≤ r := h p
  rw [hk p] at hx
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hp).1, (abs_le.mp hp).2,
    (abs_le.mp hx).1, (abs_le.mp hx).2])

theorem descend_fit {k : P → ℝ} (hk : T.dual k) (h : Near (pull E v) k r) :
    ∃ l, U.dual l ∧ Near v l r := by
  obtain ⟨n,l,hn,hl,hs⟩ := E.split hk
  exact ⟨l,hl,tail_fit E hn hs h⟩

theorem pull_distance (hv : Bounded v) : distDual T (pull E v) = distDual U v := by
  apply le_antisymm
  · apply le_dist hv
    intro l hl a ha
    exact dist_le (E.pullDual hl) (fun p => ha (E.π p))
  · apply le_dist (pull_bounded E hv)
    intro k hk a ha
    obtain ⟨l,hl,h⟩ := descend_fit E hk ha
    exact dist_le hl h

theorem pull_normal (hv : Bounded v) : distance (normals E) (pull E v) = supNorm v := by
  apply le_antisymm
  · apply csInf_le (costs_below _ _)
    exact ⟨_, E.null, fun p _ => by simpa [pull] using le_supNorm hv (E.π p)⟩
  · apply le_csInf (costs_nonempty _ (pull_bounded E hv))
    rintro a ⟨n,hn,ha⟩
    have h := tail_fit E (v := v) (k := n) (l := fun _ => 0) (r := a) hn
      (fun p => by simp) (fun p => ha p trivial)
    exact supNorm_le U.zero (fun x => by simpa using h x)

theorem pullback (hv : Bounded v) :
    supNorm (pull E v) = supNorm v ∧ defect T (pull E v) = defect U v ∧
    distDual T (pull E v) = distDual U v ∧ distance (normals E) (pull E v) = supNorm v :=
  ⟨pull_norm E hv, pull_defect E v, pull_distance E hv, pull_normal E hv⟩

theorem finite_le_distance (hf : Bounded f) : distance (finiteFits E) f ≤ distDual T f := by
  apply le_dist hf
  intro k hk a ha
  obtain ⟨n,l,hn,hl,hs⟩ := E.split hk
  apply csInf_le (costs_below _ _)
  refine ⟨n,hn,?_⟩
  intro p hp
  change E.π p = U.zero at hp
  have h := ha p
  rwa [hs p, hp, U.vanishes hl, add_zero] at h

/-- Abstract content of the compact high spectral cut. Both high pieces
are in the zero fibre and the low pieces are h-close. -/
def Cuts (d : P → P → ℝ) : Prop :=
  ∀ p q, E.π p = E.π q → ∀ h : ℝ, 0 < h → h < 1 →
    ∃ a b x y, T.sum a x p ∧ T.sum b y q ∧
      E.π a = U.zero ∧ E.π b = U.zero ∧ d x y ≤ h

def Modulus (d : P → P → ℝ) (f : P → ℝ) (L c : ℝ) :=
  ∀ p q, |f p - f q| ≤ L * d p q + c

theorem small_scale {A B L : ℝ} (hL : 0 ≤ L)
    (h : ∀ h : ℝ, 0 < h → h < 1 → A ≤ B + L*h) : A ≤ B := by
  apply close_limit
  intro δ hδ
  have hpos : 0 < L + 1 := by linarith
  let t := min (1/2 : ℝ) (δ / (L+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hδ hpos)
  have ht' : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hmul : t * (L+1) ≤ δ := (le_div_iff₀ hpos).mp (min_le_right _ _)
  linarith [h t ht ht']

theorem residual_defect {n : P → ℝ} (hn : T.dual n) (he : DefectLE T f e) :
    DefectLE T (fun p => f p - n p) e := by
  intro p q t hs
  dsimp only
  rw [T.exactSum hn hs, show f t - (n p + n q) - (f p - n p) - (f q - n q) =
    f t - f p - f q by ring]
  exact he hs

theorem split_error {a x p : P} {α : ℝ} (he : DefectLE T g e)
    (hs : T.sum a x p) (ha : |g a| ≤ α) : |g p - g x| ≤ e + α := by
  rw [show g p - g x = (g p - g a - g x) + g a by ring]
  exact (abs_add_le _ _).trans (add_le_add (he hs) ha)

theorem residual_modulus {n : P → ℝ} {d : P → P → ℝ} {L M c : ℝ}
    (hf : Modulus d f L c) (hn : Modulus d n M 0) :
    Modulus d (fun p => f p - n p) (L+M) c := by
  intro p q
  rw [show f p - n p - (f q - n q) = (f p - f q) - (n p - n q) by ring]
  exact (abs_sub _ _).trans (by linarith [hf p q, hn p q])

/-- (F), with a general slope for (N); the slope disappears in the limit. -/
theorem fiber_estimate {d : P → P → ℝ} (cut : Cuts E d) {n : P → ℝ}
    {L M D α : ℝ} (he : DefectLE T f e) (hn : E.normal n)
    (hfit : ∀ a, E.π a = U.zero → |f a - n a| ≤ α)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : Modulus d f L (2*D*e)) (hlip : Modulus d n M 0)
    {p q : P} (hpq : E.π p = E.π q) :
    |(f p - n p) - (f q - n q)| ≤ 2*α + (2+2*D)*e := by
  apply small_scale (add_nonneg hL hM)
  intro h hpos hlt
  obtain ⟨a,b,x,y,hp,hq,ha,hb,hxy⟩ := cut p q hpq h hpos hlt
  have hd := residual_defect (E.incl hn) he
  have u := abs_le.mp (split_error hd hp (hfit a ha))
  have w := abs_le.mp (split_error hd hq (hfit b hb))
  have z := abs_le.mp (residual_modulus hN hlip x y)
  dsimp only at z
  have hm := mul_le_mul_of_nonneg_left hxy (add_nonneg hL hM)
  apply abs_le.mpr
  constructor <;> linarith [u.1,u.2,w.1,w.2,z.1,z.2]

def values (g : P → ℝ) (x : Q) : Set ℝ := {a | ∃ p, E.π p = x ∧ g p = a}

def midpoint (g : P → ℝ) (x : Q) :=
  (sSup (values E g x) + sInf (values E g x)) / 2

theorem fiber_bounds (hg : Bounded g) (x : Q) :
    BddAbove (values E g x) ∧ BddBelow (values E g x) := by
  obtain ⟨B,hB⟩ := hg
  constructor
  · refine ⟨B, ?_⟩
    rintro _ ⟨p,_,rfl⟩
    exact (abs_le.mp (hB p)).2
  · refine ⟨-B, ?_⟩
    rintro _ ⟨p,_,rfl⟩
    exact (abs_le.mp (hB p)).1

theorem midpoint_near (hg : Bounded g)
    (hw : ∀ p q, E.π p = E.π q → |g p - g q| ≤ 2*r) :
    Near g (pull E (midpoint E g)) r := by
  intro p
  let V := values E g (E.π p)
  have hp : g p ∈ V := ⟨p,rfl,rfl⟩
  obtain ⟨hu,hl⟩ := fiber_bounds E hg (E.π p)
  have high : sSup V ≤ g p + 2*r := by
    apply csSup_le ⟨_,hp⟩
    rintro _ ⟨q,hq,rfl⟩
    linarith [(abs_le.mp (hw q p hq)).2]
  have low : g p - 2*r ≤ sInf V := by
    apply le_csInf ⟨_,hp⟩
    rintro _ ⟨q,hq,rfl⟩
    linarith [(abs_le.mp (hw q p hq)).1]
  change |g p - (sSup V + sInf V)/2| ≤ r
  have u : g p ≤ sSup V := le_csSup hu hp
  have l : sInf V ≤ g p := csInf_le hl hp
  apply abs_le.mpr
  constructor <;> linarith

theorem bounded_down (hg : Bounded g) (hr : Near g (pull E v) r) : Bounded v := by
  obtain ⟨B,hB⟩ := hg
  refine ⟨B+r, ?_⟩
  intro x
  obtain ⟨p,rfl⟩ := E.onto x
  have hp : |g p - v (E.π p)| ≤ r := hr p
  rw [show v (E.π p) = g p - (g p - v (E.π p)) by ring]
  exact (abs_sub _ _).trans (add_le_add (hB p) hp)

theorem perturb_defect (he : DefectLE S f e) (hr : Near f g r) :
    DefectLE S g (e+3*r) := by
  intro p q t hs
  have a := abs_le.mp (hr p)
  have b := abs_le.mp (hr q)
  have c := abs_le.mp (hr t)
  have d := abs_le.mp (he hs)
  apply abs_le.mpr
  constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]

theorem dist_shift_le {n : P → ℝ} (hg : Bounded g) (hn : S.dual n)
    (hr : Near (fun p => f p - n p) g r) : distDual S f ≤ distDual S g + r := by
  apply sub_le_iff_le_add.mp
  apply le_dist hg
  intro l hl a ha
  apply sub_le_iff_le_add.mpr
  apply dist_le (S.add hn hl)
  intro p
  dsimp only
  rw [show f p - (n p + l p) = (g p - l p) + (f p - n p - g p) by ring]
  exact (abs_add_le _ _).trans (add_le_add (ha p) (hr p))

theorem distance_perturb {n : P → ℝ} (hf : Bounded f) (hg : Bounded g)
    (hn : S.dual n) (hr : Near (fun p => f p - n p) g r) :
    |distDual S f - distDual S g| ≤ r := by
  apply abs_le.mpr
  refine ⟨?_, by linarith [dist_shift_le hg hn hr]⟩
  have hneg := S.sub S.null hn
  have hs : Near (fun p => g p - (0 - n p)) f r := by
    intro p
    rw [show g p - (0 - n p) - f p = -(f p - n p - g p) by ring, abs_neg]
    exact hr p
  linarith [dist_shift_le hf hneg hs]

/-- (D) for the actual fibre midpoints, without normalizing their value at zero. -/
theorem midpoint_descent {n : P → ℝ} (hf : Bounded f) (hn : E.normal n)
    (he : DefectLE T f e)
    (hw : ∀ p q, E.π p = E.π q → |(f p-n p)-(f q-n q)| ≤ 2*r) :
    let g := fun p => f p - n p
    let v := midpoint E g
    Bounded v ∧ Near g (pull E v) r ∧ defect U v ≤ e+3*r ∧
      |distDual T f - distDual U v| ≤ r := by
  intro g v
  have hg : Bounded g := bounded_sub hf (T.bounded (E.incl hn))
  have hr : Near g (pull E v) r := midpoint_near E hg hw
  have hv := bounded_down E hg hr
  refine ⟨hv,hr,defect_le ((pull_defect_iff E).mp
    (perturb_defect (residual_defect (E.incl hn) he) hr)),?_⟩
  rw [← pull_distance E hv]
  exact distance_perturb hf (pull_bounded E hv) (E.incl hn) hr

open Classical in
def reset (S : System P) (f : P → ℝ) (p : P) := if p = S.zero then 0 else f p

theorem reset_zero (S : System P) (f : P → ℝ) : reset S f S.zero = 0 := by
  simp [reset]

theorem reset_bounded (S : System P) (hf : Bounded f) : Bounded (reset S f) := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨B,fun p => ?_⟩
  by_cases hp : p = S.zero
  · rw [hp, reset_zero, abs_zero]
    exact (abs_nonneg _).trans (hB S.zero)
  · simpa [reset,hp] using hB p

theorem reset_defect (he : DefectLE S f e) : DefectLE S (reset S f) e := by
  intro p q t hs
  have h := error_nonneg he
  by_cases hp : p = S.zero
  · subst p
    simp [S.left hs,reset_zero,h]
  by_cases hq : q = S.zero
  · subst q
    simp [S.right hs,reset_zero,h]
  have ht : t ≠ S.zero := fun h => hp (S.proper (h ▸ hs))
  simpa [reset,hp,hq,ht] using he hs

theorem restore_distance (hf : Bounded f) (he : DefectLE S f e) :
    distDual S f ≤ max (distDual S (reset S f)) e := by
  have h := reset_bounded S hf
  by_contra! hlt
  obtain ⟨a,⟨l,hl,ha⟩,hlt'⟩ := exists_lt_of_csInf_lt (costs_nonempty (full S) h)
    (show distDual S (reset S f) < distDual S f from (max_lt_iff.mp hlt).1)
  have hu : distDual S f ≤ max a e := by
    apply dist_le (S := S) (l := l) hl
    intro p
    by_cases hp : p = S.zero
    · rw [hp, S.vanishes hl, sub_zero]
      exact le_max_of_le_right (zero_error he)
    · apply le_max_of_le_left
      simpa [reset,hp] using ha p trivial
  exact (not_lt_of_ge hu) (max_lt hlt' (max_lt_iff.mp hlt).2)

/-- All tests in both constants are data on the entire system. -/
def UniformAt (S : System P) (C : ℝ) : Prop :=
  ∀ f : P → ℝ, Bounded f → f S.zero = 0 → distDual S f ≤ C * defect S f

def FiniteAt (F : ℝ) : Prop :=
  ∀ f : P → ℝ, Bounded f → f T.zero = 0 → distance (finiteFits E) f ≤ F * defect T f

theorem uniform_unnormalized {G : ℝ} (hG : 1 ≤ G) (hu : UniformAt S G)
    (hf : Bounded f) (he : DefectLE S f e) : distDual S f ≤ G*e := by
  apply (restore_distance hf he).trans
  apply max_le
  · exact (hu _ (reset_bounded S hf) (reset_zero _ _)).trans
      (mul_le_mul_of_nonneg_left (defect_le (reset_defect he)) (by linarith))
  · exact le_mul_of_one_le_left (error_nonneg he) hG

theorem uniform_restrict {C : ℝ} (h : UniformAt T C) :
    FiniteAt E C ∧ UniformAt U C := by
  constructor
  · intro f hf hz
    exact (finite_le_distance E hf).trans (h f hf hz)
  · intro v hv hz
    have ht := h _ (pull_bounded E hv) (by simp [pull,E.zero,hz])
    rwa [pull_distance E hv,pull_defect E] at ht

/-- Geometric inputs not supplied by projection lifting alone. The (N)
hypothesis is required only for bounded data normalized at zero. -/
structure Geometry (D : ℝ) where
  d : P → P → ℝ
  cut : Cuts E d
  lip : ∀ n, E.normal n → ∃ M, 0 ≤ M ∧ Modulus d n M 0
  regular : ∀ f, Bounded f → f T.zero = 0 → ∀ e, DefectLE T f e →
    ∃ L, 0 ≤ L ∧ Modulus d f L (2*D*e)

variable {D G F : ℝ}

/-- (F) and (D) at every positive slack above the finite-rank infimum. -/
theorem quantitative_descent (H : Geometry E D) (hf : Bounded f) (hz : f T.zero = 0)
    (he : DefectLE T f e) {ρ : ℝ} (hρ : 0 < ρ) :
    let α := distance (finiteFits E) f + ρ
    let R := α + (1+D)*e
    ∃ n v, E.normal n ∧ (∀ p, E.π p = U.zero → |f p - n p| ≤ α) ∧
      (∀ p q, E.π p = E.π q → |(f p-n p)-(f q-n q)| ≤ 2*α + (2+2*D)*e) ∧
      v = midpoint E (fun p => f p - n p) ∧ Bounded v ∧
      Near (fun p => f p - n p) (pull E v) R ∧ defect U v ≤ e + 3*R ∧
      |distDual T f - distDual U v| ≤ R := by
  intro α R
  obtain ⟨n,hn,ha⟩ := approx (finiteFits E) hf hρ
  obtain ⟨M,hM,hm⟩ := H.lip n hn
  obtain ⟨L,hL,hl⟩ := H.regular f hf hz e he
  have hw : ∀ p q, E.π p = E.π q → |(f p-n p)-(f q-n q)| ≤ 2*α + (2+2*D)*e :=
    fun _ _ hpq => fiber_estimate E H.cut he hn ha hL hM hl hm hpq
  refine ⟨n,_,hn,ha,hw,rfl,?_⟩
  apply midpoint_descent E hf hn he
  rw [show 2*R = 2*α + (2+2*D)*e by unfold R; ring]
  exact hw

theorem pointwise_bound (H : Geometry E D) (hG : 1 ≤ G) (hu : UniformAt U G)
    (hf : Bounded f) (hz : f T.zero = 0) (he : DefectLE T f e) :
    let R := distance (finiteFits E) f + (1+D)*e
    distDual T f ≤ R + G * (e + 3*R) := by
  intro R
  apply small_scale (show 0 ≤ 1+3*G by linarith)
  intro ρ hρ _
  obtain ⟨n,v,_,_,_,_,hv,_,hd,hr⟩ := quantitative_descent E H hf hz he hρ
  have hb := uniform_unnormalized hG hu hv (defect_bound U hv)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ G))
  unfold R
  linarith only [hb', (abs_le.mp hr).2]

def combined (F D G : ℝ) := F+1+D + G*(1+3*(F+1+D))

theorem uniform_combine (H : Geometry E D) (hF : FiniteAt E F) (hG : 1 ≤ G)
    (hu : UniformAt U G) : UniformAt T (combined F D G) := by
  intro f hf hz
  have ha := hF f hf hz
  have hb := pointwise_bound E H hG hu hf hz (defect_bound T hf)
  unfold combined
  have hmul := mul_le_mul_of_nonneg_left ha (show 0 ≤ G by linarith)
  linarith only [ha,hb,hmul]

theorem uniform_mono {A B : ℝ} (ha : UniformAt S A) (hab : A ≤ B) : UniformAt S B := by
  intro f hf hz
  exact (ha f hf hz).trans (mul_le_mul_of_nonneg_right hab (error_nonneg (defect_bound S hf)))

theorem uniform_iff (H : Geometry E D) :
    (∃ C, UniformAt T C) ↔ (∃ F, FiniteAt E F) ∧ (∃ G, UniformAt U G) := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨ha,hb⟩ := uniform_restrict E hC
    exact ⟨⟨C,ha⟩,⟨C,hb⟩⟩
  · rintro ⟨⟨F,hF⟩,⟨G,hG⟩⟩
    exact ⟨_, uniform_combine E H hF (le_max_left 1 G)
      (uniform_mono hG (le_max_right 1 G))⟩

/-- The upper-bound formulation of costs agrees with the infimum of
the actual restricted suprema (also for normal and finite-rank fits). -/
theorem distance_eq_inf_sup (A : Fits P) (hf : Bounded f) :
    distance A f = ⨅ l : {l // A.cls l},
      supNorm (fun p : {p // A.test p} => f p - l.val p) := by
  obtain ⟨p,hp⟩ := A.point
  letI : Nonempty {l // A.cls l} := ⟨⟨_,A.null⟩⟩
  let c := fun l : {l // A.cls l} =>
    supNorm (fun p : {p // A.test p} => f p - l.val p)
  have hcost (l : {l // A.cls l}) : c l ∈ costs A f := by
    obtain ⟨B,hB⟩ := bounded_sub hf (A.bounded l.property)
    refine ⟨l.val,l.property,fun q hq => ?_⟩
    exact le_supNorm (f := fun x : {x // A.test x} => f x - l.val x)
      ⟨B,fun x => hB x⟩ ⟨q,hq⟩
  have below : BddBelow (Set.range c) :=
    (costs_below A f).mono (by rintro _ ⟨l,rfl⟩; exact hcost l)
  apply le_antisymm
  · exact le_ciInf (fun l => csInf_le (costs_below A f) (hcost l))
  · apply le_csInf (costs_nonempty A hf)
    rintro a ⟨l,hl,ha⟩
    apply (ciInf_le below ⟨l,hl⟩).trans
    exact supNorm_le (⟨p,hp⟩ : {p // A.test p}) (fun q => ha q q.property)

theorem exact_descent (h : T.dual (pull E v)) : U.dual v := by
  obtain ⟨l,hl,ha⟩ := descend_fit E (v := v) (r := 0) h (fun p => by simp)
  have heq : v = l := funext fun x => sub_eq_zero.mp
    (abs_eq_zero.mp (le_antisymm (ha x) (abs_nonneg _)))
  exact heq.symm ▸ hl

/-- Compactness in the topology of pointwise convergence on projections.
This is an additional input for attainment and finite-corner gluing only. -/
def ballDual (S : System P) (B : ℝ) :=
  {k : P → ℝ | S.dual k ∧ ∀ p, |k p| ≤ B}

def CompactDual (S : System P) := ∀ B, IsCompact (ballDual S B)

theorem closed_test (f : P → ℝ) (p : P) (r : ℝ) :
    IsClosed {k : P → ℝ | |f p - k p| ≤ r} :=
  isClosed_le (continuous_const.sub (continuous_apply p)).abs continuous_const

theorem finite_batch_fit {B : ℝ} (hc : CompactDual T)
    (hbatch : ∀ s : Finset {p // E.π p = U.zero},
      ∃ k ∈ ballDual T B, ∀ p ∈ s, |f p.val - k p.val| ≤ r) :
    ∃ n, E.normal n ∧ ∀ p, E.π p = U.zero → |f p - n p| ≤ r := by
  let t := fun p : {p // E.π p = U.zero} => {k : P → ℝ | |f p.val - k p.val| ≤ r}
  have hint := (hc B).inter_iInter_nonempty t (fun p => closed_test f p.val r)
  have hfin : ∀ s : Finset {p // E.π p = U.zero},
      (ballDual T B ∩ ⋂ p ∈ s, t p).Nonempty := by
    intro s
    obtain ⟨k,hk,hs⟩ := hbatch s
    exact ⟨k,hk,Set.mem_iInter₂.mpr hs⟩
  obtain ⟨k,hk,ht⟩ := hint hfin
  obtain ⟨n,l,hn,hl,hkl⟩ := E.split hk.1
  refine ⟨n,hn,fun p hp => ?_⟩
  have h : |f p - k p| ≤ r := Set.mem_iInter.mp ht ⟨p,hp⟩
  rwa [hkl p,hp,U.vanishes hl,add_zero] at h

/-- No sequential compactness assumption: intersect the closed error
constraints for all positive tolerances inside a single bounded dual ball. -/
theorem attain_distance (hc : CompactDual S) (hf : Bounded f) :
    ∃ k, S.dual k ∧ Near f k (distDual S f) := by
  let a := distDual S f
  let B := supNorm f + (a+1)
  let t := fun δ : {x : ℝ // 0 < x} => {k : P → ℝ | Near f k (a+δ.val)}
  have hclosed (δ : {x : ℝ // 0 < x}) : IsClosed (t δ) := by
    have ht : t δ = ⋂ p, {k : P → ℝ | |f p - k p| ≤ a+δ.val} := by
      ext k
      simp [t,Near]
    rw [ht]
    exact isClosed_iInter fun p => closed_test f p _
  have hfin (s : Finset {x : ℝ // 0 < x}) :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ δ ∈ s, ρ ≤ δ.val := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
    | @insert δ s _ ih =>
      obtain ⟨ρ,hρ,h1,hs⟩ := ih
      refine ⟨min ρ δ.val,lt_min hρ δ.property,(min_le_left _ _).trans h1,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs x h)
  have hint : (ballDual S B ∩ ⋂ δ, t δ).Nonempty := by
    apply (hc B).inter_iInter_nonempty t hclosed
    intro s
    obtain ⟨ρ,hρ,h1,hs⟩ := hfin s
    obtain ⟨k,hk,ha⟩ := approx (full S) hf hρ
    have he : Near f k (a+ρ) := fun p => ha p trivial
    refine ⟨k,⟨hk,fun p => ?_⟩,Set.mem_iInter₂.mpr ?_⟩
    · rw [show k p = f p - (f p - k p) by ring]
      exact (abs_sub _ _).trans (add_le_add (le_supNorm hf p)
        ((he p).trans (add_le_add_left h1 a)))
    · intro δ hδ p
      exact (he p).trans (add_le_add_left (hs δ hδ) a)
  obtain ⟨k,hk,ht⟩ := hint
  refine ⟨k,hk.1,fun p => close_limit fun δ hδ => ?_⟩
  have h : Near f k (a+δ) := Set.mem_iInter.mp ht ⟨δ,hδ⟩
  exact h p

include E in
theorem attained_down (hc : CompactDual T) (hv : Bounded v) :
    ∃ l, U.dual l ∧ Near v l (distDual U v) := by
  obtain ⟨k,hk,ha⟩ := attain_distance hc (pull_bounded E hv)
  rw [pull_distance E hv] at ha
  exact descend_fit E hk ha

include E in
theorem exact_of_uniform {C : ℝ} (hc : CompactDual T) (hu : UniformAt T C)
    (hv : Bounded v) (hex : DefectLE U v 0) : U.dual v := by
  have hz := abs_eq_zero.mp (le_antisymm (zero_error hex) (abs_nonneg _))
  have h := (uniform_restrict E hu).2 v hv hz
  rw [le_antisymm (defect_le hex) (error_nonneg (defect_bound U hv)),mul_zero] at h
  obtain ⟨l,hl,ha⟩ := attained_down E hc hv
  have heq : v = l := funext fun x => sub_eq_zero.mp
    (abs_eq_zero.mp (le_antisymm ((ha x).trans h) (abs_nonneg _)))
  exact heq.symm ▸ hl

/-- Projection inclusion and bounded extension by compression for a corner.
No fitting or uniform stability conclusion is included in these fields. -/
structure Corner (T : System P) where
  carrier : Set P
  localSys : System carrier
  zero : localSys.zero.val = T.zero
  sum : ∀ {p q t}, localSys.sum p q t → T.sum p.val q.val t.val
  extendDual : ∀ l, localSys.dual l → ∀ B : ℝ, (∀ p, |l p| ≤ B) →
    ∃ k ∈ ballDual T (2*B), ∀ p : carrier, k p.val = l p

theorem corner_fit (A : Corner T) (hc : CompactDual A.localSys)
    (hF : 0 ≤ F) (hu : UniformAt A.localSys F) (hf : Bounded f) (hz : f T.zero = 0) :
    ∃ k ∈ ballDual T (2*(supNorm f + F * defect T f)),
      ∀ p ∈ A.carrier, |f p - k p| ≤ F * defect T f := by
  let u := fun p : A.carrier => f p.val
  have hb : Bounded u := ⟨supNorm f,fun p => le_supNorm hf p.val⟩
  have hd : DefectLE A.localSys u (defect T f) := by
    intro p q t hs
    exact defect_bound T hf (A.sum hs)
  have h0 : u A.localSys.zero = 0 := by simp [u,A.zero,hz]
  obtain ⟨l,hl,ha⟩ := attain_distance hc hb
  have hr : Near u l (F * defect T f) :=
    fun p => (ha p).trans ((hu u hb h0).trans (mul_le_mul_of_nonneg_left (defect_le hd) hF))
  have hbound (p : A.carrier) : |l p| ≤ supNorm f + F * defect T f := by
    rw [show l p = u p - (u p - l p) by ring]
    exact (abs_sub _ _).trans (add_le_add (le_supNorm hf p.val) (hr p))
  obtain ⟨k,hk,he⟩ := A.extendDual l hl _ hbound
  refine ⟨k,hk,fun p hp => ?_⟩
  have hkp : k p = l ⟨p,hp⟩ := he ⟨p,hp⟩
  rw [hkp]
  exact hr ⟨p,hp⟩

/-- Dimensions may run through any unbounded set. The covering condition
is for arbitrary finite batches, not a fixed coordinate exhaustion. -/
theorem finite_of_unbounded_corners (hc : CompactDual T) (hF : 0 ≤ F)
    (dim : Corner T → ℕ) (good : Set ℕ)
    (hunbounded : ∀ m, ∃ d ∈ good, m ≤ d)
    (cover : ∀ s : Finset {p // E.π p = U.zero}, ∃ m, ∀ d, m ≤ d →
      ∃ A : Corner T, dim A = d ∧ ∀ p ∈ s, p.val ∈ A.carrier)
    (localFit : ∀ A, dim A ∈ good → CompactDual A.localSys ∧ UniformAt A.localSys F) :
    FiniteAt E F := by
  intro f hf hz
  have hbatch : ∀ s : Finset {p // E.π p = U.zero},
      ∃ k ∈ ballDual T (2*(supNorm f + F * defect T f)),
        ∀ p ∈ s, |f p.val - k p.val| ≤ F * defect T f := by
    intro s
    obtain ⟨m,hm⟩ := cover s
    obtain ⟨d,hd,hmd⟩ := hunbounded m
    obtain ⟨A,hA,hs⟩ := hm d hmd
    obtain ⟨hcomp,hu⟩ := localFit A (hA.symm ▸ hd)
    obtain ⟨k,hk,hfit⟩ := corner_fit A hcomp hF hu hf hz
    exact ⟨k,hk,fun p hp => hfit p.val (hs p hp)⟩
  obtain ⟨n,hn,hfit⟩ := finite_batch_fit E hc hbatch
  exact csInf_le (costs_below _ _) ⟨n,hn,hfit⟩

end

end EMG.Quotient
