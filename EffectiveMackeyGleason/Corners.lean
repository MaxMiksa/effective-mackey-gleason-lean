import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Zorn
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.BooleanAlgebra

/-! Projection-level arguments for III.2–6. The ambient lattice is NOT distributive.
The fields below are inputs, not a construction of projections from operators. -/
namespace EMG.Corners

universe u

theorem maximalSelection {I : Type*} (good : I → Prop) (rel : I → I → Prop)
    (sym : ∀ i j, rel i j → rel j i) (irr : ∀ i, good i → ¬ rel i i) :
    ∃ s : Set I, (∀ i ∈ s, good i) ∧ s.Pairwise rel ∧
      ∀ i, good i → (∀ j ∈ s, rel i j) → False := by
  let S : Set (Set I) := {s | (∀ i ∈ s, good i) ∧ s.Pairwise rel}
  have ub : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ t ∈ S, ∀ s ∈ c, s ⊆ t := by
    intro c hc chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hs => Set.subset_sUnion_of_mem hs⟩
    · rintro i ⟨s, hs, hi⟩
      exact (hc hs).1 i hi
    · rintro i ⟨s, hs, hi⟩ j ⟨t, ht, hj⟩ ne
      by_cases e : s = t
      · subst t
        exact (hc hs).2 hi hj ne
      rcases chain hs ht e with h | h
      · exact (hc ht).2 (h hi) hj ne
      · exact (hc hs).2 hi (h hj) ne
  obtain ⟨s, hs, hm⟩ := zorn_subset S ub
  refine ⟨s, hs.1, hs.2, ?_⟩
  intro i gi hi
  have ins : insert i s ∈ S := by
    constructor
    · rintro j (rfl | hj)
      · exact gi
      · exact hs.1 j hj
    · rintro j (rfl | hj) k (rfl | hk) ne
      · exact (ne rfl).elim
      · exact hi _ hk
      · exact sym _ _ (hi _ hj)
      · exact hs.2 hj hk ne
  exact irr i gi (hi i (hm ins (Set.subset_insert i s) (Set.mem_insert i s)))

variable {P : Type u} [CompleteLattice P] [HasCompl P]

/-- Ambient Murray–von Neumann geometry. The sum law has no cross condition. -/
class Geometry (P : Type u) [CompleteLattice P] [HasCompl P] where
  anti : ∀ {p q : P}, p ≤ q → qᶜ ≤ pᶜ
  inv : ∀ p : P, pᶜᶜ = p
  dis : ∀ p : P, p ⊓ pᶜ = ⊥
  diff : ∀ {p q : P}, p ≤ q → p ⊔ (q ⊓ pᶜ) = q
  cancel : ∀ {p q : P}, p ≤ qᶜ → (p ⊔ q) ⊓ qᶜ = p
  c : P → P
  central : P → Prop
  cen : ∀ p, central (c p)
  ext : ∀ p, p ≤ c p
  least : ∀ {p z}, central z → p ≤ z → c p ≤ z
  neg : ∀ {z}, central z → central zᶜ
  meet : ∀ {z w}, central z → central w → central (z ⊓ w)
  cut : ∀ {z}, central z → ∀ p, c (z ⊓ p) = z ⊓ c p
  dist : ∀ {z}, central z → ∀ p q, z ⊓ (p ⊔ q) = z ⊓ p ⊔ z ⊓ q
  parts : ∀ {z}, central z → ∀ p, z ⊓ p ⊔ zᶜ ⊓ p = p
  eqv : P → P → Prop
  refl : ∀ p, eqv p p
  sym : ∀ {p q}, eqv p q → eqv q p
  trans : ∀ {p q r}, eqv p q → eqv q r → eqv p r
  supp : ∀ {p q}, eqv p q → c p = c q
  restrict : ∀ {z}, central z → ∀ {p q}, eqv p q → eqv (z ⊓ p) (z ⊓ q)
  transport : ∀ {p q}, eqv p q → ∃ f : P → P, Monotone f ∧ f p = q ∧
    (∀ a ≤ p, eqv a (f a)) ∧ (∀ a < p, f a < q) ∧
    ∀ a ≤ p, ∀ b ≤ p, a ≤ bᶜ → f a ≤ (f b)ᶜ
  add : ∀ {a b d e}, a ≤ bᶜ → d ≤ eᶜ → eqv a d → eqv b e → eqv (a ⊔ b) (d ⊔ e)
  sum : ∀ {I : Type u} (f g : I → P), (∀ i, eqv (f i) (g i)) →
    (∀ i j, i ≠ j → f i ≤ (f j)ᶜ) → (∀ i j, i ≠ j → g i ≤ (g j)ᶜ) →
    eqv (⨆ i, f i) (⨆ i, g i)
  polar : ∀ {p q}, c p ⊓ c q ≠ ⊥ → ∃ a ≤ p, ∃ b ≤ q, a ≠ ⊥ ∧ eqv a b

open Geometry
variable [Geometry P]

local infix:50 " ≈ₚ " => Geometry.eqv

def Emb (p q : P) := ∃ a ≤ q, p ≈ₚ a
def FiniteP (p : P) := ∀ a ≤ p, p ≈ₚ a → a = p
def Abelian (p : P) := ∀ a ≤ p, a = c a ⊓ p

theorem flip {p q : P} (h : p ≤ qᶜ) : q ≤ pᶜ := by
  simpa only [inv] using anti h

theorem selfOrtho {p : P} (h : p ≤ pᶜ) : p = ⊥ :=
  (inf_eq_left.mpr h).symm.trans (dis p)

theorem cMono {p q : P} (h : p ≤ q) : c p ≤ c q := least (cen q) (h.trans (ext q))

theorem cBot : c (⊥ : P) = ⊥ := by
  have h := meet (cen (⊤ : P)) (neg (cen ⊤))
  rw [dis] at h
  exact bot_unique (least h le_rfl)

theorem cZero {p : P} (h : c p = ⊥) : p = ⊥ := bot_unique ((ext p).trans_eq h)

theorem eqNonzero {p q : P} (h : p ≈ₚ q) (hp : p ≠ ⊥) : q ≠ ⊥ := by
  rintro rfl
  exact hp (cZero ((supp h).trans cBot))

theorem embLe {p q : P} (h : p ≤ q) : Emb p q := ⟨p, h, refl p⟩
theorem embEq {p q : P} (h : p ≈ₚ q) : Emb p q := ⟨q, le_rfl, h⟩

theorem embTrans {p q r : P} (h : Emb p q) (k : Emb q r) : Emb p r := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := k
  obtain ⟨f, mf, fe, ef, _⟩ := transport eb
  exact ⟨f a, (mf ha).trans (fe.le.trans hb), trans ea (ef a ha)⟩

theorem embCut {p q z : P} (hz : central z) (h : Emb p q) : Emb (z ⊓ p) (z ⊓ q) := by
  obtain ⟨a, ha, e⟩ := h
  exact ⟨_, inf_le_inf_left _ ha, restrict hz e⟩

theorem embAdd {a b p q : P} (ab : a ≤ bᶜ) (pq : p ≤ qᶜ)
    (ha : Emb a p) (hb : Emb b q) : Emb (a ⊔ b) (p ⊔ q) := by
  obtain ⟨x, hx, ex⟩ := ha
  obtain ⟨y, hy, ey⟩ := hb
  exact ⟨_, sup_le_sup hx hy, add ab (hx.trans (pq.trans (anti hy))) ex ey⟩

/-- Cantor–Bernstein via a fixed point of D ↦ (p-q) ∨ f(D). -/
theorem bernsteinBelow {p q : P} (h : q ≤ p) (k : Emb p q) : p ≈ₚ q := by
  obtain ⟨b, hb, eb⟩ := k
  obtain ⟨f, mf, fe, ef, _⟩ := transport eb
  let d := p ⊓ qᶜ
  let F := fun a => d ⊔ f a
  have m : Monotone F := fun _ _ l => sup_le_sup_left (mf l) _
  let S := {a : P | a ≤ p ∧ a ≤ F a}
  let D := sSup S
  have dp : D ≤ p := sSup_le fun _ ha => ha.1
  have df : D ≤ F D := sSup_le fun _ ha => ha.2.trans (m (le_sSup ha))
  have fq : f D ≤ q := (mf dp).trans (fe.le.trans hb)
  have fd : F D ≤ D := le_sSup (show F D ∈ S from ⟨sup_le inf_le_left (fq.trans h), m df⟩)
  have de : D = d ⊔ f D := le_antisymm df fd
  let r := p ⊓ Dᶜ
  have fr : f D ≤ rᶜ := (le_sup_right.trans fd).trans (flip (show r ≤ Dᶜ from inf_le_right))
  have ep : D ⊔ r = p := diff dp
  have er : (f D ⊔ r) ⊔ d = p := by
    rw [sup_comm, ← sup_assoc, ← de, ep]
  have dr : r ≤ dᶜ := inf_le_right.trans (anti (le_sup_left.trans fd))
  have dq : d ≤ qᶜ := inf_le_right
  have eq : f D ⊔ r = q := by
    calc
      _ = ((f D ⊔ r) ⊔ d) ⊓ dᶜ := (cancel (sup_le (fq.trans (flip dq)) dr)).symm
      _ = (q ⊔ d) ⊓ dᶜ := by rw [er, show q ⊔ d = p from diff h]
      _ = q := cancel (flip dq)
  have e := add (flip (show r ≤ Dᶜ from inf_le_right)) fr (ef D dp) (refl r)
  rwa [ep, eq] at e

theorem bernstein {p q : P} (h : Emb p q) (k : Emb q p) : p ≈ₚ q := by
  obtain ⟨b, hb, e⟩ := k
  exact trans (bernsteinBelow hb (embTrans h (embEq e))) (sym e)

theorem orthSup {I : Type*} {f : I → P} {p : P} (h : ∀ i, p ≤ (f i)ᶜ) :
    p ≤ (⨆ i, f i)ᶜ := flip (iSup_le fun i => flip (h i))

theorem cutOrtho (z p q : P) : z ⊓ p ≤ (zᶜ ⊓ q)ᶜ :=
  inf_le_left.trans (flip inf_le_left)

theorem cutJoin {z p q : P} (hz : central z)
    (h : Emb (z ⊓ p) (z ⊓ q)) (k : Emb (zᶜ ⊓ p) (zᶜ ⊓ q)) : Emb p q := by
  have e := embAdd (cutOrtho z p p) (cutOrtho z q q) h k
  rwa [parts hz, parts hz] at e

theorem cutZero {z p : P} (hz : central z) (h : z ⊓ c p = ⊥) : z ⊓ p = ⊥ :=
  cZero ((cut hz p).trans h)

theorem cutFull {z p : P} (hz : central z) (h : z ≤ c p) : c (z ⊓ p) = z :=
  (cut hz p).trans (inf_eq_left.mpr h)

theorem cutNZ {z p : P} (hz : central z) (nz : z ≠ ⊥) (h : z ≤ c p) : z ⊓ p ≠ ⊥ := by
  intro e
  exact nz ((cutFull hz h).symm.trans (by rw [e, cBot]))

theorem exhausted {p a : P} (ha : a ≤ p) (h : p ⊓ aᶜ = ⊥) : a = p := by
  simpa only [h, sup_bot_eq] using diff ha

theorem cutExhausted {z p a : P} (hz : central z) (ha : a ≤ p)
    (h : z ⊓ (p ⊓ aᶜ) = ⊥) : z ⊓ a = z ⊓ p := by
  have e := dist hz a (p ⊓ aᶜ)
  rwa [diff ha, h, sup_bot_eq, eq_comm] at e

/-- Independent initial and final families, allowing a constraint on the initial side. -/
theorem maximalMatching (A : P → Prop)
    (closed : ∀ {I : Type u} (f : I → P), (∀ i, A (f i)) → A (⨆ i, f i))
    (p q : P) :
    ∃ a ≤ p, ∃ b ≤ q, A a ∧ a ≈ₚ b ∧
      ∀ x ≤ p ⊓ aᶜ, A x → x ≠ ⊥ → ¬ Emb x (q ⊓ bᶜ) := by
  let G := fun i : P × P => i.1 ≤ p ∧ i.2 ≤ q ∧ A i.1 ∧ i.1 ≠ ⊥ ∧ i.1 ≈ₚ i.2
  let L := fun i j : P × P => i.1 ≤ j.1ᶜ ∧ i.2 ≤ j.2ᶜ
  obtain ⟨s, g, l, mx⟩ := maximalSelection G L (fun _ _ h => ⟨flip h.1, flip h.2⟩)
    (fun _ h k => h.2.2.2.1 (selfOrtho k.1))
  let f := fun i : s => i.val.1
  let t := fun i : s => i.val.2
  have gl : ∀ i : s, G i := fun i => g i i.property
  have ll : ∀ i j : s, i ≠ j → L i j :=
    fun i j ne => l i.property j.property (fun e => ne (Subtype.ext e))
  refine ⟨_, iSup_le (f := f) fun i => (gl i).1, _, iSup_le (f := t) fun i => (gl i).2.1,
    closed f (fun i => (gl i).2.2.1), Geometry.sum f t (fun i => (gl i).2.2.2.2)
      (fun i j ne => (ll i j ne).1) (fun i j ne => (ll i j ne).2), ?_⟩
  rintro x hx ax nx ⟨y, hy, e⟩
  exact mx (x,y) ⟨hx.trans inf_le_left, hy.trans inf_le_left, ax, nx, e⟩
    fun i hi => ⟨hx.trans (inf_le_right.trans (anti (le_iSup f ⟨i,hi⟩))),
      hy.trans (inf_le_right.trans (anti (le_iSup t ⟨i,hi⟩)))⟩

theorem comparison (p q : P) : ∃ z : P, central z ∧ Emb (z ⊓ p) (z ⊓ q) ∧
    Emb (zᶜ ⊓ q) (zᶜ ⊓ p) := by
  obtain ⟨a, ha, b, hb, _, e, mx⟩ := maximalMatching (fun _ => True) (fun _ _ => trivial) p q
  have sep : c (p ⊓ aᶜ) ⊓ c (q ⊓ bᶜ) = ⊥ := by
    by_contra h
    obtain ⟨x, hx, y, hy, nx, ex⟩ := polar h
    exact mx x hx trivial nx ⟨y, hy, ex⟩
  let w := c (p ⊓ aᶜ)
  have hw : central w := cen _
  refine ⟨wᶜ, neg hw, ?_, ?_⟩
  · have zero : wᶜ ⊓ (p ⊓ aᶜ) = ⊥ := cutZero (neg hw) (by rw [inf_comm]; exact dis w)
    rw [← cutExhausted (neg hw) ha zero]
    exact ⟨_, inf_le_inf_left _ hb, restrict (neg hw) e⟩
  · rw [inv, ← cutExhausted hw hb (cutZero hw sep)]
    exact ⟨_, inf_le_inf_left _ ha, restrict hw (sym e)⟩

theorem failedComparison {p q : P} (h : ¬ Emb p q) :
    ∃ w : P, central w ∧ w ≠ ⊥ ∧ w ≤ c p ∧ Emb (w ⊓ q) (w ⊓ p) := by
  obtain ⟨z,hz,e,k⟩ := comparison p q
  refine ⟨zᶜ ⊓ c p, meet (neg hz) (cen _), ?_, inf_le_right, ?_⟩
  · intro zero
    apply h
    apply cutJoin hz e
    rw [cutZero (neg hz) zero]
    exact embLe bot_le
  · have l := embCut (cen p) k
    rwa [← inf_assoc, ← inf_assoc, inf_comm (c p)] at l

theorem abBelow {a b : P} (ha : Abelian a) (h : b ≤ a) : Abelian b := by
  intro x hx
  exact le_antisymm (le_inf (ext _) hx)
    ((inf_le_inf_left _ h).trans (ha x (hx.trans h)).ge)

theorem abFinite {a : P} (ha : Abelian a) : FiniteP a := by
  intro b hb e
  exact (ha b hb).trans (by rw [← supp e, inf_eq_right.mpr (ext a)])

theorem abEmb {a t : P} (ha : Abelian a) (h : c a ≤ c t) : Emb a t := by
  obtain ⟨z,hz,l,k⟩ := comparison a t
  apply cutJoin hz l
  obtain ⟨x,hx,ex⟩ := k
  refine ⟨_, le_rfl, sym (?_ : zᶜ ⊓ t ≈ₚ zᶜ ⊓ a)⟩
  have xe : x = zᶜ ⊓ a := le_antisymm hx (by
    have r := ha x (hx.trans inf_le_right)
    rw [← supp ex, cut (neg hz)] at r
    exact (le_inf (le_inf inf_le_left (inf_le_right.trans ((ext a).trans h))) inf_le_right).trans r.ge)
  exact xe ▸ ex

/-- Diagonal projections; detection is the spectral/MASA input, not a pairing assumption. -/
structure Diagonal (P : Type u) [CompleteLattice P] [HasCompl P] [Geometry P] where
  mem : P → Prop
  top : mem ⊤
  compl : ∀ {p}, mem p → mem pᶜ
  inf : ∀ {p q}, mem p → mem q → mem (p ⊓ q)
  sup : ∀ {p q}, mem p → mem q → mem (p ⊔ q)
  center : ∀ {z}, central z → mem z
  sums : ∀ {I : Type u} (f : I → P), (∀ i, mem (f i)) → mem (⨆ i, f i)
  detect : ∀ {d}, mem d → ¬ Abelian d → ∃ b ≤ d, mem b ∧ b ≠ c b ⊓ d

variable (A : Diagonal P)

def Pair (d : P) := ∃ p ≤ d, ∃ q ≤ d, A.mem p ∧ A.mem q ∧ p ≠ ⊥ ∧ p ≤ qᶜ ∧ p ≈ₚ q

def Diffuse (d : P) := ∀ a ≤ d, A.mem a → a ≠ ⊥ → ¬ Abelian a

def NoFinite (d : P) := ∀ a ≤ d, A.mem a → a ≠ ⊥ → ¬ FiniteP a

theorem pairUp {a d : P} (h : a ≤ d) (e : Pair A a) : Pair A d := by
  obtain ⟨p,hp,q,hq,r⟩ := e
  exact ⟨p,hp.trans h,q,hq.trans h,r⟩

theorem abNoPair {d : P} (h : Abelian d) : ¬ Pair A d := by
  rintro ⟨p,hp,q,hq,_,_,np,o,e⟩
  have pq : p = q := (h p hp).trans ((congrArg (· ⊓ d) (supp e)).trans (h q hq).symm)
  exact np (selfOrtho (pq.symm ▸ o : p ≤ pᶜ))

theorem localSplit {d : P} (ad : A.mem d) (nd : ¬ Abelian d) :
    ∃ p ≤ d, ∃ q ≤ d, A.mem p ∧ A.mem q ∧ p ≠ ⊥ ∧ p ≤ qᶜ ∧ c p = c q := by
  obtain ⟨b,hb,ab,ne⟩ := A.detect ad nd
  let t := d ⊓ bᶜ
  let z := c b ⊓ c t
  have hz : central z := meet (cen b) (cen t)
  have nz : z ≠ ⊥ := by
    intro zero
    apply ne
    exact (inf_eq_right.mpr (ext b)).symm.trans (cutExhausted (cen b) hb (cutZero (cen b) zero))
  exact ⟨z ⊓ b, inf_le_right.trans hb, z ⊓ t, inf_le_right.trans inf_le_left,
    A.inf (A.center hz) ab, A.inf (A.center hz) (A.inf ad (A.compl ab)),
    cutNZ hz nz inf_le_left, inf_le_right.trans (flip (inf_le_right.trans inf_le_right)),
    (cutFull hz (show z ≤ c b from inf_le_left)).trans (cutFull hz inf_le_right).symm⟩

/-- Local finite and purely infinite arguments are separated from the residual step. -/
def FiniteLocal := ∀ d, A.mem d → d ≠ ⊥ → FiniteP d → Diffuse A d → Pair A d
def InfiniteLocal := ∀ d, A.mem d → d ≠ ⊥ → NoFinite A d → Pair A d

theorem abDense (fin : FiniteLocal A) (inft : InfiniteLocal A)
    {r : P} (free : ¬ Pair A r) {d : P} (hd : d ≤ r) (ad : A.mem d) (nd : d ≠ ⊥) :
    ∃ a ≤ d, A.mem a ∧ a ≠ ⊥ ∧ Abelian a := by
  by_contra bad
  have df : Diffuse A d := fun a ha aa na ab => bad ⟨a,ha,aa,na,ab⟩
  have nf : NoFinite A d := fun a ha aa na fa =>
    free (pairUp A (ha.trans hd) (fin a aa na fa (fun x hx => df x (hx.trans ha))))
  exact free (pairUp A hd (inft d ad nd nf))

/-- Split a hypothetical nonabelian remainder first. This avoids any appeal to
an infinite direct integral of abelian corners. -/
theorem residual (fin : FiniteLocal A) (inft : InfiniteLocal A) {r : P} (ar : A.mem r) :
    Abelian r ↔ ¬ Pair A r := by
  refine ⟨abNoPair A, ?_⟩
  intro free
  by_contra bad
  obtain ⟨p,hp,q,hq,ap,aq,np,o,eq⟩ := localSplit A ar bad
  obtain ⟨a,ha,aa,na,ba⟩ := abDense A fin inft free hp ap np
  have aq' := A.inf (A.center (cen a)) aq
  have nq := cutNZ (cen a) (fun h => na (cZero h)) ((cMono ha).trans_eq eq)
  obtain ⟨b,hb,ab,nb,bb⟩ := abDense A fin inft free (inf_le_right.trans hq) aq' nq
  have l := least (cen a) (hb.trans inf_le_left)
  have e := cutFull (cen b) l
  have u := abBelow ba (show c b ⊓ a ≤ a from inf_le_right)
  exact free ⟨b,hb.trans (inf_le_right.trans hq),_,inf_le_right.trans (ha.trans hp),
    ab,A.inf (A.center (cen b)) aa,nb,
    flip (inf_le_right.trans (ha.trans (o.trans (anti (hb.trans inf_le_right))))),
    bernstein (abEmb bb e.ge) (abEmb u e.le)⟩

def Endpoints (i : P × P) := i.1 ⊔ i.2
def GoodPair (i : P × P) := A.mem i.1 ∧ A.mem i.2 ∧ i.1 ≠ ⊥ ∧ i.1 ≤ i.2ᶜ ∧ i.1 ≈ₚ i.2

def MaxPairs (s : Set (P × P)) :=
  (∀ i ∈ s, GoodPair A i) ∧ s.Pairwise (fun i j => Endpoints i ≤ (Endpoints j)ᶜ) ∧
    ∀ i, GoodPair A i → (∀ j ∈ s, Endpoints i ≤ (Endpoints j)ᶜ) → False

theorem maximalPairs : ∃ s, MaxPairs A s :=
  maximalSelection (GoodPair A) (fun i j => Endpoints i ≤ (Endpoints j)ᶜ)
    (fun _ _ h => flip h) (fun _ h k => h.2.2.1
      (bot_unique (le_sup_left.trans (selfOrtho k).le)))

def LeftSum (s : Set (P × P)) := ⨆ i : s, i.val.1
def RightSum (s : Set (P × P)) := ⨆ i : s, i.val.2

structure Partition (x y r : P) : Prop where
  ax : A.mem x
  ay : A.mem y
  ar : A.mem r
  xy : x ≤ yᶜ
  rest : r = (x ⊔ y)ᶜ
  eq : x ≈ₚ y
  ab : Abelian r

theorem partitionOfMaximal (fin : FiniteLocal A) (inft : InfiniteLocal A)
    {s : Set (P × P)} (m : MaxPairs A s) :
    Partition A (LeftSum s) (RightSum s) (LeftSum s ⊔ RightSum s)ᶜ := by
  let f := fun i : s => i.val.1
  let g := fun i : s => i.val.2
  have good : ∀ i : s, GoodPair A i := fun i => m.1 i i.property
  have sep : ∀ i j : s, i ≠ j → Endpoints i.val ≤ (Endpoints j.val)ᶜ :=
    fun i j ne => m.2.1 i.property j.property (fun e => ne (Subtype.ext e))
  have ax := A.sums f (fun i => (good i).1)
  have ay := A.sums g (fun i => (good i).2.1)
  have ar := A.compl (A.sup ax ay)
  refine ⟨ax,ay,ar,?_,rfl,Geometry.sum f g (fun i => (good i).2.2.2.2)
    (fun i j ne => le_sup_left.trans ((sep i j ne).trans (anti le_sup_left)))
    (fun i j ne => le_sup_right.trans ((sep i j ne).trans (anti le_sup_right))),
    (residual A fin inft ar).mpr ?_⟩
  · apply iSup_le
    intro i
    apply orthSup
    intro j
    by_cases e : i = j
    · subst j
      exact (good i).2.2.2.1
    exact le_sup_left.trans ((sep i j e).trans (anti le_sup_right))
  · rintro ⟨p,hp,q,hq,ap,aq,np,o,e⟩
    exact m.2.2 (p,q) ⟨ap,aq,np,o,e⟩ fun i hi =>
      (sup_le hp hq).trans (anti (sup_le_sup (le_iSup f ⟨i,hi⟩) (le_iSup g ⟨i,hi⟩)))

/-- Projection formulation of the exclusion of a central type I₂ summand. -/
def NoI2 (P : Type u) [CompleteLattice P] [HasCompl P] [Geometry P] :=
  ∀ u : P, central u → ∀ a b, a ≤ bᶜ → a ≈ₚ b → Abelian a → u = a ⊔ b → u = ⊥

theorem supOrtho {p q r : P} (h : p ≤ qᶜ) (k : p ≤ rᶜ) : p ≤ (q ⊔ r)ᶜ :=
  flip (sup_le (flip h) (flip k))

theorem cutVanish {u p : P} (h : u ≤ pᶜ) : u ⊓ p = ⊥ :=
  selfOrtho (inf_le_left.trans (h.trans (anti inf_le_right)))

theorem vanishEq {u p q : P} (hu : central u) (h : u ⊓ p = ⊥) (e : p ≈ₚ q) :
    u ⊓ q = ⊥ := cZero ((supp (restrict hu (sym e))).trans (by rw [h,cBot]))

/-- Reserve y for x. The entire unused target b, including the exterior corner,
has full ambient support: its missing central part would be type I₂. -/
theorem reserveTarget (no : NoI2 P) {x x' r r' y y' : P}
    (xx : x ≈ₚ x') (rr : r ≈ₚ r') (xy : x ≈ₚ y) (yy : y ≈ₚ y')
    (ar : Abelian r) (ro : r ≤ r'ᶜ)
    (free : y' ≤ (((x ⊔ r) ⊔ (x' ⊔ r')) ⊔ y)ᶜ) :
    c ((((x ⊔ r) ⊔ (x' ⊔ r')) ⊔ y)ᶜ) = ⊤ := by
  let t := ((x ⊔ r) ⊔ (x' ⊔ r')) ⊔ y
  let u := (c tᶜ)ᶜ
  have hu : central u := neg (cen _)
  have ut : u ≤ t := (anti (ext tᶜ)).trans_eq (inv t)
  have uy' : u ⊓ y' = ⊥ := cutVanish (anti (free.trans (ext tᶜ)))
  have uy := vanishEq hu uy' (sym yy)
  have ux := vanishEq hu uy (sym xy)
  have ux' := vanishEq hu ux xx
  have zero : u = ⊥ := by
    apply no u hu (u ⊓ r) (u ⊓ r') (inf_le_right.trans (ro.trans (anti inf_le_right)))
      (restrict hu rr) (abBelow ar inf_le_right)
    calc
      u = u ⊓ t := (inf_eq_left.mpr ut).symm
      _ = _ := by simp only [t, dist hu, ux, ux', uy, bot_sup_eq, sup_bot_eq]
  apply top_unique
  have z : (c tᶜ)ᶜ = ⊥ := zero
  have a := parts (cen tᶜ) ⊤
  rw [z, bot_inf_eq, sup_bot_eq, inf_top_eq] at a
  exact a.ge

/-- Two matrix diagonals of the generic corner. Only the first diagonal
must transport equivalence and the abelian-corner property. -/
structure Copies (P : Type u) (M : Type*) [CompleteLattice P] [HasCompl P] [Geometry P]
    [CompleteLattice M] [HasCompl M] [Geometry M] where
  first : P → M
  second : P → M
  join₁ : ∀ p q, first (p ⊔ q) = first p ⊔ first q
  join₂ : ∀ p q, second (p ⊔ q) = second p ⊔ second q
  orth₁ : ∀ {p q}, p ≤ qᶜ → first p ≤ (first q)ᶜ
  orth₂ : ∀ {p q}, p ≤ qᶜ → second p ≤ (second q)ᶜ
  cross : ∀ p q, first p ≤ (second q)ᶜ
  twin : ∀ p, first p ≈ₚ second p
  mapEq : ∀ {p q}, p ≈ₚ q → first p ≈ₚ first q
  corner : ∀ {p}, Abelian p → Abelian (first p)

variable {M : Type*} [CompleteLattice M] [HasCompl M] [Geometry M]

def Third (B : Copies P M) (p : P) := Emb (B.first p) (B.first p ⊔ B.second p)ᶜ

theorem thirdCopies (B : Copies P M) (no : NoI2 M) {x y r : P} (h : Partition A x y r) :
    Third B (x ⊔ r) ∧ Third B y := by
  have xr : x ≤ rᶜ := flip (h.rest.le.trans (anti le_sup_left))
  have ry : r ≤ yᶜ := h.rest.le.trans (anti le_sup_right)
  have o := sup_le h.xy ry
  have xy := B.mapEq h.eq
  refine ⟨?_, ⟨_,supOrtho (B.orth₁ h.xy) (B.cross x y),sym xy⟩⟩
  let s := B.first (x ⊔ r) ⊔ B.second (x ⊔ r)
  have free : B.second y ≤ (s ⊔ B.first y)ᶜ :=
    supOrtho (supOrtho (flip (B.cross _ _)) (B.orth₂ (flip o))) (flip (B.cross _ _))
  have full : c (s ⊔ B.first y)ᶜ = ⊤ := by
    unfold s at free ⊢
    rw [B.join₁,B.join₂] at free ⊢
    exact reserveTarget no (B.twin x) (B.twin r) xy (B.twin y)
      (B.corner h.ab) (B.cross _ _) free
  have er := abEmb (B.corner h.ab) (show c (B.first r) ≤ c (s ⊔ B.first y)ᶜ from
    le_top.trans_eq full.symm)
  have e := embAdd (B.orth₁ xr) (flip (anti (show B.first y ≤ s ⊔ B.first y from le_sup_right)))
    (embEq xy) er
  have ys : B.first y ≤ sᶜ := supOrtho (B.orth₁ (flip o)) (B.cross _ _)
  have l : Emb (B.first x ⊔ B.first r) sᶜ :=
    embTrans e (embLe (sup_le ys (anti le_sup_left)))
  rw [← B.join₁] at l
  exact l

theorem partitionThird (B : Copies P M) (no : NoI2 M)
    (fin : FiniteLocal A) (inft : InfiniteLocal A) :
    ∃ f g, A.mem f ∧ A.mem g ∧ f ≤ gᶜ ∧ f ⊔ g = ⊤ ∧ Third B f ∧ Third B g := by
  obtain ⟨s,ms⟩ := maximalPairs A
  have h := partitionOfMaximal A fin inft ms
  refine ⟨_,_,A.sup h.ax h.ar,h.ay,sup_le h.xy (anti le_sup_right),?_,thirdCopies A B no h⟩
  rw [sup_right_comm]
  simpa only [top_inf_eq] using diff (show LeftSum s ⊔ RightSum s ≤ ⊤ from le_top)

theorem finiteBelow {p q : P} (fp : FiniteP p) (hq : q ≤ p) : FiniteP q := by
  intro x hx e
  let r := p ⊓ qᶜ
  have qr : q ≤ rᶜ := flip inf_le_right
  have t := add qr (hx.trans qr) e (refl r)
  have u : q ⊔ r = p := diff hq
  rw [u] at t
  have v := fp _ (sup_le (hx.trans hq) inf_le_left) t
  exact (cancel (hx.trans qr)).symm.trans (by rw [v, ← u]; exact cancel qr)

theorem finiteRigid {p q : P} (fp : FiniteP p) (hq : q ≤ p) (h : Emb p q) : q = p :=
  fp q hq (bernsteinBelow hq h)

/-- A maximal family need not be indexed by the centre. Maximise disjoint
endpoint pairs of equal support; a nonzero remainder itself splits locally. -/
theorem fullSplit {d : P} (ad : A.mem d) (df : Diffuse A d) :
    ∃ p ≤ d, ∃ q ≤ d, A.mem p ∧ A.mem q ∧ p ≤ qᶜ ∧ p ⊔ q = d ∧ c p = c d ∧ c q = c d := by
  let G := fun i : P × P => i.1 ≤ d ∧ i.2 ≤ d ∧ A.mem i.1 ∧ A.mem i.2 ∧
    i.1 ≠ ⊥ ∧ i.1 ≤ i.2ᶜ ∧ c i.1 = c i.2
  obtain ⟨s,g,l,mx⟩ := maximalSelection G (fun i j => Endpoints i ≤ (Endpoints j)ᶜ)
    (fun _ _ h => flip h) (fun _ h k => h.2.2.2.2.1
      (bot_unique (le_sup_left.trans (selfOrtho k).le)))
  let f := fun i : s => i.val.1
  let t := fun i : s => i.val.2
  let p := ⨆ i, f i
  let q := ⨆ i, t i
  have gg : ∀ i : s, G i := fun i => g i i.property
  have hp : p ≤ d := iSup_le fun i => (gg i).1
  have hq : q ≤ d := iSup_le fun i => (gg i).2.1
  have ap := A.sums f fun i => (gg i).2.2.1
  have aq := A.sums t fun i => (gg i).2.2.2.1
  have o : p ≤ qᶜ := by
    apply iSup_le
    intro i
    apply orthSup
    intro j
    by_cases e : i = j
    · subst j
      exact (gg i).2.2.2.2.2.1
    exact le_sup_left.trans ((l i.property j.property (fun h => e (Subtype.ext h))).trans
      (anti le_sup_right))
  have cover : p ⊔ q = d := by
    apply exhausted (sup_le hp hq)
    by_contra nz
    have ar := A.inf ad (A.compl (A.sup ap aq))
    obtain ⟨a,ha,b,hb,aa,ab,na,ob,eq⟩ := localSplit A ar (df _ inf_le_left ar nz)
    exact mx (a,b) ⟨ha.trans inf_le_left,hb.trans inf_le_left,aa,ab,na,ob,eq⟩
      fun i hi => (sup_le ha hb).trans (inf_le_right.trans
        (anti (sup_le_sup (le_iSup f ⟨i,hi⟩) (le_iSup t ⟨i,hi⟩))))
  have eq : ∀ i : s, c (f i) = c (t i) := fun i => (gg i).2.2.2.2.2.2
  refine ⟨p,hp,q,hq,ap,aq,o,cover,le_antisymm (cMono hp) (least (cen p) ?_),
    le_antisymm (cMono hq) (least (cen q) ?_)⟩
  · exact cover.ge.trans (sup_le (ext p) (iSup_le fun i =>
      (ext (t i)).trans ((eq i).ge.trans (cMono (le_iSup f i)))))
  · exact cover.ge.trans (sup_le (iSup_le fun i =>
      (ext (f i)).trans ((eq i).le.trans (cMono (le_iSup t i)))) (ext q))

theorem sumNat (f g : ℕ → P) (e : ∀ i, f i ≈ₚ g i)
    (o : ∀ i j, i ≠ j → f i ≤ (f j)ᶜ) (v : ∀ i j, i ≠ j → g i ≤ (g j)ᶜ) :
    (⨆ i, f i) ≈ₚ (⨆ i, g i) := by
  have liftEq : ∀ a : ℕ → P, (⨆ i : ULift.{u} ℕ, a i.down) = ⨆ i, a i :=
    fun a => le_antisymm (iSup_le fun i => le_iSup a i.down)
      (iSup_le fun i => le_iSup (fun j : ULift.{u} ℕ => a j.down) ⟨i⟩)
  have h := Geometry.sum (fun i : ULift.{u} ℕ => f i.down) (fun i => g i.down)
    (fun i => e i.down) (fun i j ne => o _ _ (fun l => ne (ULift.ext _ _ l)))
    (fun i j ne => v _ _ (fun l => ne (ULift.ext _ _ l)))
  rwa [liftEq f,liftEq g] at h

theorem finiteShift {d h : P} (fd : FiniteP d) (nh : h ≠ ⊥)
    (f : ℕ → P) (hf : ∀ i, f i ≤ d) (ef : ∀ i, h ≈ₚ f i)
    (of' : ∀ i j, i ≠ j → f i ≤ (f j)ᶜ) : False := by
  have e := sumNat f (fun i => f (i+1)) (fun i => trans (sym (ef i)) (ef _)) of'
    (fun _ _ ne => of' _ _ (fun e => ne (Nat.succ.inj e)))
  have l : (⨆ i, f (i+1)) ≤ ⨆ i, f i := iSup_le fun i => le_iSup f _
  have t := finiteBelow fd (iSup_le hf) _ l e
  have v : f 0 ≤ (⨆ i, f (i+1))ᶜ := orthSup fun i => of' _ _ (Nat.zero_ne_add_one i)
  rw [t] at v
  exact eqNonzero (ef 0) nh (selfOrtho (v.trans (anti (le_iSup f 0))))

/-- Iterating a splitting step inside a finite corner cannot keep producing
copies of a fixed nonzero projection, even if the copies are not diagonal. -/
theorem finiteDescent {d h : P} (fd : FiniteP d) (nh : h ≠ ⊥)
    (S : Set P) (start : S.Nonempty)
    (step : ∀ b : S, ∃ a : S, ∃ x : P, a.val ≤ b.val ∧ x ≤ d ∧ x ≤ a.valᶜ ∧
      x ≤ b.val ∧ h ≈ₚ x) : False := by
  classical
  let next := fun b => (step b).choose
  let piece := fun b => (step b).choose_spec.choose
  let b : ℕ → S := Nat.rec ⟨start.choose,start.choose_spec⟩ (fun _ t => next t)
  let f := fun i => piece (b i)
  have props : ∀ i, (b (i+1)).val ≤ (b i).val ∧ f i ≤ d ∧ f i ≤ (b (i+1)).valᶜ ∧
      f i ≤ (b i).val ∧ h ≈ₚ f i := fun i => (step (b i)).choose_spec.choose_spec
  have weak : ∀ i j, i ≤ j → (b j).val ≤ (b i).val := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact (props _).1.trans ih
  have sep : ∀ i j, i < j → f i ≤ (f j)ᶜ := fun i j lt =>
    (props i).2.2.1.trans (anti ((props j).2.2.2.1.trans (weak _ _ lt)))
  apply finiteShift fd nh f (fun i => (props i).2.1) (fun i => (props i).2.2.2.2)
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact sep i j lt
  · exact flip (sep j i gt)

theorem finiteSmall {d b h : P} (fd : FiniteP d) (df : Diffuse A d)
    (bd : b ≤ d) (ab : A.mem b) (over : c b ⊓ c h ≠ ⊥) :
    ∃ a ≤ b, A.mem a ∧ a ≠ ⊥ ∧ Emb a h := by
  let z := c b ⊓ c h
  have hz : central z := meet (cen b) (cen h)
  let S := {t : P | t ≤ b ∧ A.mem t ∧ c t = z}
  have start : S.Nonempty := ⟨z ⊓ b,inf_le_right,A.inf (A.center hz) ab,cutFull hz inf_le_left⟩
  by_contra bad
  apply finiteDescent fd (cutNZ hz over (show z ≤ c h from inf_le_right)) S start
  intro t
  obtain ⟨tb,at',ct⟩ := t.property
  obtain ⟨a,ha,q,hq,aa,aq,o,_,ca,cq⟩ :=
    fullSplit A at' (fun x hx => df x (hx.trans (tb.trans bd)))
  have e : Emb (z ⊓ h) q := by
    by_contra fail
    obtain ⟨w,hw,nw,l,k⟩ := failedComparison fail
    rw [cutFull hz (show z ≤ c h from inf_le_right),← ct,← cq] at l
    exact bad ⟨_,inf_le_right.trans (hq.trans tb),A.inf (A.center hw) aq,
      cutNZ hw nw l,embTrans k (embLe (inf_le_right.trans inf_le_right))⟩
  obtain ⟨x,hx,ex⟩ := e
  exact ⟨⟨a,ha.trans tb,aa,ca.trans ct⟩,x,ha,hx.trans (hq.trans (tb.trans bd)),
    hx.trans (flip o),hx.trans hq,ex⟩

/-- Only the initial sum is diagonal. Finiteness forces the ambient final sum
to be the prescribed diagonal projection p. -/
theorem saturate {d p q : P} (fd : FiniteP d) (df : Diffuse A d)
    (pd : p ≤ d) (qd : q ≤ d) (aq : A.mem q) (e : Emb p q) :
    ∃ a ≤ q, A.mem a ∧ a ≈ₚ p := by
  obtain ⟨a,ha,b,hb,aa,eq,mx⟩ := maximalMatching A.mem A.sums q p
  have sep : c (q ⊓ aᶜ) ⊓ c (p ⊓ bᶜ) = ⊥ := by
    by_contra over
    obtain ⟨x,hx,ax,nx,k⟩ := finiteSmall A fd df (inf_le_left.trans qd)
      (A.inf aq (A.compl aa)) over
    exact mx x hx ax nx k
  let w := c (p ⊓ bᶜ)
  have hw : central w := cen _
  have k := embCut hw e
  rw [← cutExhausted hw ha (cutZero hw (by rw [inf_comm]; exact sep))] at k
  have full := finiteRigid (finiteBelow fd (inf_le_right.trans pd)) (inf_le_inf_left w hb)
    (embTrans k (embEq (restrict hw eq)))
  have le : p ⊓ bᶜ ≤ b := (le_inf (ext _) inf_le_left).trans (full.ge.trans inf_le_right)
  have be := exhausted hb (selfOrtho (le.trans (flip inf_le_right)))
  exact ⟨a,ha,aa,be ▸ eq⟩

theorem finiteLocalPairing : FiniteLocal A := by
  intro d ad nd fd df
  obtain ⟨p,hp,q,hq,ap,aq,np,o,eq⟩ := localSplit A ad (df d le_rfl ad nd)
  by_cases e : Emb p q
  · obtain ⟨a,ha,aa,ea⟩ := saturate A fd df hp hq aq e
    exact ⟨p,hp,a,ha.trans hq,ap,aa,np,o.trans (anti ha),sym ea⟩
  obtain ⟨w,hw,nw,l,k⟩ := failedComparison e
  obtain ⟨a,ha,aa,ea⟩ := saturate A fd df (inf_le_right.trans hq)
    (inf_le_right.trans hp) (A.inf (A.center hw) ap) k
  exact ⟨_,inf_le_right.trans hq,a,ha.trans (inf_le_right.trans hp),A.inf (A.center hw) aq,
    aa,cutNZ hw nw (l.trans_eq eq),inf_le_right.trans ((flip o).trans
      (anti (ha.trans inf_le_right))),sym ea⟩

/-- Stable finiteness at the binary-sum level is an analytic input. -/
def Stable (P : Type u) [CompleteLattice P] [HasCompl P] [Geometry P] :=
  ∀ {a b : P}, a ≤ bᶜ → FiniteP a → FiniteP b → FiniteP (a ⊔ b)

def Large (p : P) := ∀ z, central z → z ≠ ⊥ → z ≤ c p → ¬ FiniteP (z ⊓ p)
def Doubles (p : P) := ∃ a ≤ p, ∃ b ≤ p, a ≤ bᶜ ∧ p ≈ₚ a ∧ p ≈ₚ b

theorem finiteTransfer {p q : P} (fp : FiniteP p) (e : p ≈ₚ q) : FiniteP q := by
  obtain ⟨f,_,_,ef,lt,_⟩ := transport (sym e)
  intro a ha ea
  by_contra ne
  have l := lt a (lt_of_le_of_ne ha ne)
  exact l.ne (fp _ l.le (trans e (trans ea (ef _ ha))))

theorem finiteEmb {p q : P} (fq : FiniteP q) (h : Emb p q) : FiniteP p := by
  obtain ⟨a,ha,e⟩ := h
  exact finiteTransfer (finiteBelow fq ha) (sym e)

theorem finiteIntoLarge {p q : P} (fp : FiniteP p) (lq : Large q) (h : c p ≤ c q) :
    Emb p q := by
  by_contra bad
  obtain ⟨w,hw,nw,l,k⟩ := failedComparison bad
  exact lq w hw nw (l.trans h) (finiteEmb (finiteBelow fp inf_le_right) k)

theorem packTwo {p q t : P} (dt : Doubles t) (o : p ≤ qᶜ) (a : Emb p t) (b : Emb q t) :
    Emb (p ⊔ q) t := by
  obtain ⟨x,hx,y,hy,xy,ex,ey⟩ := dt
  exact embTrans (embAdd o xy (embTrans a (embEq ex)) (embTrans b (embEq ey)))
    (embLe (sup_le hx hy))

theorem absorb {p q : P} (dp : Doubles p) (o : p ≤ qᶜ) (h : Emb q p) :
    p ⊔ q ≈ₚ p := bernstein (packTwo dp o (embLe le_rfl) h) (embLe le_sup_left)

theorem infiniteSequence {p : P} (np : ¬ FiniteP p) :
    ∃ f : ℕ → P, (∀ i, f i ≤ p) ∧ f 0 ≠ ⊥ ∧ (∀ i, f 0 ≈ₚ f i) ∧
      ∀ i j, i ≠ j → f i ≤ (f j)ᶜ := by
  have ex : ∃ b ≤ p, p ≈ₚ b ∧ b ≠ p := by
    by_contra bad
    exact np fun b hb e => by
      by_contra ne
      exact bad ⟨b,hb,e,ne⟩
  obtain ⟨b,hb,e,ne⟩ := ex
  obtain ⟨t,mt,et,eq,_,sep⟩ := transport e
  let f : ℕ → P := Nat.rec (p ⊓ bᶜ) (fun _ a => t a)
  have le : ∀ i, f i ≤ p := by
    intro i
    induction i with
    | zero => exact inf_le_left
    | succ _ ih => exact (mt ih).trans (et.le.trans hb)
  have each : ∀ i, f 0 ≈ₚ f i := by
    intro i
    induction i with
    | zero => exact refl _
    | succ i ih => exact trans ih (eq _ (le i))
  have o : ∀ i j, i < j → f i ≤ (f j)ᶜ := by
    intro i
    induction i with
    | zero =>
      intro j lt
      cases j with
      | zero => exact (Nat.lt_irrefl _ lt).elim
      | succ j => exact inf_le_right.trans (anti ((mt (le j)).trans et.le))
    | succ i ih =>
      intro j lt
      cases j with
      | zero => exact (Nat.not_lt_zero _ lt).elim
      | succ j => exact sep _ (le i) _ (le j) (ih j (Nat.lt_of_succ_lt_succ lt))
  refine ⟨f,le,fun h => ne (exhausted hb h),each,?_⟩
  intro i j ne'
  rcases lt_or_gt_of_ne ne' with l | l
  · exact o i j l
  · exact flip (o j i l)

theorem infiniteDoublePiece {p : P} (np : ¬ FiniteP p) :
    ∃ a ≤ p, a ≠ ⊥ ∧ Doubles a := by
  obtain ⟨f,h,n,e,o⟩ := infiniteSequence np
  let g := fun i => f (2*i)
  let t := fun i => f (2*i+1)
  refine ⟨⨆ i, f i,iSup_le h,fun z => n (bot_unique ((le_iSup f 0).trans_eq z)),
    ⨆ i, g i,iSup_le fun i => le_iSup f _,⨆ i, t i,iSup_le fun i => le_iSup f _,
    iSup_le fun i => orthSup fun j => o _ _ (by omega),?_,?_⟩
  · exact sumNat f g (fun i => trans (sym (e i)) (e _)) o (fun i j ne => o _ _ (by omega))
  · exact sumNat f t (fun i => trans (sym (e i)) (e _)) o (fun i j ne => o _ _ (by omega))

theorem largeCore (stable : Stable P) {p r : P} (lp : Large p) (rp : r ≤ p)
    (fr : FiniteP (p ⊓ rᶜ)) :
    c p = c r ∧ Large r := by
  have cutInf : ∀ z, central z → z ≠ ⊥ → z ≤ c p → ¬ FiniteP (z ⊓ r) := by
    intro z hz nz l f
    apply lp z hz nz l
    have fo := stable (show z ⊓ r ≤ (z ⊓ (p ⊓ rᶜ))ᶜ from
      inf_le_right.trans (flip (inf_le_right.trans inf_le_right))) f (finiteBelow fr inf_le_right)
    rwa [← dist hz,diff rp] at fo
  have cz := meet (cen p) (neg (cen r))
  have zero : c p ⊓ (c r)ᶜ = ⊥ := by
    by_contra nz
    apply cutInf _ cz nz inf_le_left
    rw [cutVanish (inf_le_right.trans (anti (ext r)) : c p ⊓ (c r)ᶜ ≤ rᶜ)]
    exact fun _ ha _ => bot_unique ha
  exact ⟨(exhausted (cMono rp) zero).symm,fun z hz nz l => cutInf z hz nz (l.trans (cMono rp))⟩

theorem largeDoubles (stable : Stable P) {p : P} (lp : Large p) : Doubles p := by
  let G := fun a : P => a ≤ p ∧ a ≠ ⊥ ∧ Doubles a
  obtain ⟨s,g,o,mx⟩ := maximalSelection G (fun a b => a ≤ bᶜ) (fun _ _ h => flip h)
    (fun _ h k => h.2.1 (selfOrtho k))
  let f := fun i : s => i.val
  let r := ⨆ i, f i
  have rp : r ≤ p := iSup_le fun i => (g i i.property).1
  have fr : FiniteP (p ⊓ rᶜ) := by
    by_contra bad
    obtain ⟨a,ha,na,da⟩ := infiniteDoublePiece bad
    exact mx a ⟨ha.trans inf_le_left,na,da⟩ fun b hb =>
      ha.trans (inf_le_right.trans (anti (le_iSup f ⟨b,hb⟩)))
  have orth : ∀ i j : s, i ≠ j → f i ≤ (f j)ᶜ :=
    fun i j n => o i.property j.property (fun e => n (Subtype.ext e))
  have pieces : ∀ i : s, ∃ a b, a ≤ f i ∧ b ≤ f i ∧ a ≤ bᶜ ∧ f i ≈ₚ a ∧ f i ≈ₚ b := by
    intro i
    obtain ⟨a,ha,b,hb,h⟩ := (g i i.property).2.2
    exact ⟨a,b,ha,hb,h⟩
  let a := fun i => (pieces i).choose
  let b := fun i => (pieces i).choose_spec.choose
  have h := fun i => (pieces i).choose_spec.choose_spec
  have ea : r ≈ₚ (⨆ i, a i) := Geometry.sum f a (fun i => (h i).2.2.2.1) orth
    (fun i j n => (h i).1.trans ((orth i j n).trans (anti (h j).1)))
  have eb : r ≈ₚ (⨆ i, b i) := Geometry.sum f b (fun i => (h i).2.2.2.2) orth
    (fun i j n => (h i).2.1.trans ((orth i j n).trans (anti (h j).2.1)))
  have ar : (⨆ i, a i) ≤ r := iSup_le fun i => (h i).1.trans (le_iSup f i)
  have br : (⨆ i, b i) ≤ r := iSup_le fun i => (h i).2.1.trans (le_iSup f i)
  have ab : (⨆ i, a i) ≤ (⨆ i, b i)ᶜ := by
    apply iSup_le
    intro i
    apply orthSup
    intro j
    by_cases e : i = j
    · subst j
      exact (h i).2.2.1
    exact (h i).1.trans ((orth i j e).trans (anti (h j).2.1))
  obtain ⟨cr,lr⟩ := largeCore stable lp rp fr
  have e := absorb (show Doubles r from ⟨_,ar,_,br,ab,ea,eb⟩) (flip inf_le_right)
    (finiteIntoLarge fr lr ((cMono inf_le_left).trans_eq cr))
  rw [diff rp] at e
  exact ⟨_,ar.trans rp,_,br.trans rp,ab,trans e ea,trans e eb⟩

theorem largeHalving (stable : Stable P) (lp : Large (⊤ : P))
    {x y r : P} (h : Partition A x y r) :
    Emb r x ∧ (x ⊔ r) ≈ₚ ⊤ ∧ (⊤ : P) ≈ₚ y := by
  have all : (x ⊔ y) ⊔ r = ⊤ := by
    rw [h.rest]
    simpa only [top_inf_eq] using diff (show x ⊔ y ≤ ⊤ from le_top)
  have core : ∀ z, central z → z ≠ ⊥ → ¬ FiniteP (z ⊓ x) := by
    intro z hz nz f
    apply lp z hz nz (le_top.trans (ext ⊤))
    have fy := finiteTransfer f (restrict hz h.eq)
    have fxy := stable (inf_le_right.trans (h.xy.trans (anti inf_le_right))) f fy
    rw [← dist hz] at fxy
    have fr := finiteBelow (abFinite h.ab) (show z ⊓ r ≤ r from inf_le_right)
    have t := stable (inf_le_right.trans (flip (inf_le_right.trans h.rest.le))) fxy fr
    rwa [← dist hz, all] at t
  have lx : Large x := fun z hz nz _ => core z hz nz
  have cx : c x = ⊤ := by
    have nz : (c x)ᶜ = ⊥ := by
      by_contra ne
      apply core _ (neg (cen x)) ne
      rw [cutVanish (anti (ext x))]
      exact fun _ ha _ => bot_unique ha
    have l := parts (cen x) ⊤
    rwa [nz,bot_inf_eq,sup_bot_eq,inf_top_eq] at l
  have dx := largeDoubles stable lx
  have er := finiteIntoLarge (abFinite h.ab) lx (le_top.trans_eq cx.symm)
  have ex := absorb dx (flip (h.rest.le.trans (anti le_sup_left))) er
  have all' : (x ⊔ r) ⊔ y = ⊤ := by rw [sup_right_comm,all]
  have et := packTwo dx (sup_le h.xy (h.rest.le.trans (anti le_sup_right))) (embEq ex)
    (embEq (sym h.eq))
  rw [all'] at et
  have e := bernstein et (embLe le_top)
  exact ⟨er,trans ex (sym e),trans e h.eq⟩

/-- σ-finiteness is measured in the ambient projection lattice. -/
def SigmaP (p : P) := ∀ (I : Type u) (f : I → P), (∀ i, f i ≤ p) →
  (∀ i, f i ≠ ⊥) → (∀ i j, i ≠ j → f i ≤ (f j)ᶜ) → Countable I

def SigmaDense (P : Type u) [CompleteLattice P] [HasCompl P] :=
  ∀ p : P, p ≠ ⊥ → ∃ a ≤ p, a ≠ ⊥ ∧ SigmaP a

theorem sigmaEmbBelow {p q : P} (sq : SigmaP q) (e : Emb p q) : SigmaP p := by
  obtain ⟨a,ha,ea⟩ := e
  obtain ⟨t,mt,et,eq,_,sep⟩ := transport ea
  intro I f hf nf of'
  exact sq I (fun i => t (f i)) (fun i => (mt (hf i)).trans (et.le.trans ha))
    (fun i => eqNonzero (eq _ (hf i)) (nf i))
    (fun i j n => sep _ (hf i) _ (hf j) (of' i j n))

theorem decompose (p : P) (D : P → Prop)
    (dense : ∀ b ≤ p, b ≠ ⊥ → ∃ a ≤ b, a ≠ ⊥ ∧ D a) :
    ∃ (I : Type u) (f : I → P), (∀ i, D (f i)) ∧ (∀ i, f i ≠ ⊥) ∧
      (∀ i j, i ≠ j → f i ≤ (f j)ᶜ) ∧ (⨆ i, f i) = p := by
  obtain ⟨s,g,o,mx⟩ := maximalSelection (fun a => a ≤ p ∧ a ≠ ⊥ ∧ D a)
    (fun a b => a ≤ bᶜ) (fun _ _ h => flip h) (fun _ h k => h.2.1 (selfOrtho k))
  let f := fun i : s => i.val
  refine ⟨s,f,fun i => (g i i.property).2.2,fun i => (g i i.property).2.1,
    fun i j n => o i.property j.property (fun e => n (Subtype.ext e)),
    exhausted (iSup_le fun i => (g i i.property).1) ?_⟩
  by_contra nz
  obtain ⟨a,ha,na,da⟩ := dense _ inf_le_left nz
  exact mx a ⟨ha.trans inf_le_left,na,da⟩ fun b hb =>
    ha.trans (inf_le_right.trans (anti (le_iSup f ⟨b,hb⟩)))

theorem countableCopies (stable : Stable P) {q : P} (lq : Large q) :
    ∃ f : ℕ → P, (∀ i, f i ≤ q) ∧ (∀ i, q ≈ₚ f i) ∧ ∀ i j, i ≠ j → f i ≤ (f j)ᶜ := by
  obtain ⟨a,ha,b,hb,o,ea,eb⟩ := largeDoubles stable lq
  obtain ⟨t,mt,et,eq,_,sep⟩ := transport eb
  let f : ℕ → P := Nat.rec a (fun _ x => t x)
  have le : ∀ i, f i ≤ q := by
    intro i
    induction i with
    | zero => exact ha
    | succ _ ih => exact (mt ih).trans (et.le.trans hb)
  have each : ∀ i, q ≈ₚ f i := by
    intro i
    induction i with
    | zero => exact ea
    | succ i ih => exact trans ih (eq _ (le i))
  have orth : ∀ i j, i < j → f i ≤ (f j)ᶜ := by
    intro i
    induction i with
    | zero =>
      intro j lt
      cases j with
      | zero => exact (Nat.lt_irrefl _ lt).elim
      | succ j => exact o.trans (anti ((mt (le j)).trans et.le))
    | succ i ih =>
      intro j lt
      cases j with
      | zero => exact (Nat.not_lt_zero _ lt).elim
      | succ j => exact sep _ (le i) _ (le j) (ih j (Nat.lt_of_succ_lt_succ lt))
  refine ⟨f,le,each,?_⟩
  intro i j n
  rcases lt_or_gt_of_ne n with l | l
  · exact orth i j l
  · exact flip (orth j i l)

theorem countablePack (stable : Stable P) {q : P} (lq : Large q)
    {I : Type u} [Countable I] (f : I → P) (o : ∀ i j, i ≠ j → f i ≤ (f j)ᶜ)
    (e : ∀ i, Emb (f i) q) : Emb (⨆ i, f i) q := by
  obtain ⟨t,ht,et,ot⟩ := countableCopies stable lq
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat I
  have ex := fun i => embTrans (e i) (embEq (et (k i)))
  let g := fun i => (ex i).choose
  have h := fun i => (ex i).choose_spec
  exact ⟨_,iSup_le (f := g) fun i => (h i).1.trans (ht _),
    Geometry.sum f g (fun i => (h i).2) o (fun i j n =>
      (h i).1.trans ((ot _ _ (fun a => n (hk a))).trans (anti (h j).1)))⟩

theorem sigmaIntoLarge (stable : Stable P) {p q : P} (sp : SigmaP p)
    (lq : Large q) (h : c p ≤ c q) : Emb p q := by
  have dense : ∀ b ≤ p, b ≠ ⊥ → ∃ a ≤ b, a ≠ ⊥ ∧ Emb a q := by
    intro b hb nb
    have l := (cMono hb).trans h
    obtain ⟨a,ha,t,ht,na,e⟩ := polar (show c b ⊓ c q ≠ ⊥ by
      rw [inf_eq_left.mpr l]; exact fun z => nb (cZero z))
    exact ⟨a,ha,na,t,ht,e⟩
  obtain ⟨I,f,e,n,o,s⟩ := decompose p (fun a => Emb a q) dense
  haveI := sp I f (fun i => (le_iSup f i).trans_eq s) n o
  exact s ▸ countablePack stable lq f o e

theorem cutSum {z : P} (hz : central z) {I : Type u} (f : I → P) :
    z ⊓ (⨆ i, f i) = ⨆ i, z ⊓ f i := by
  let t := ⨆ i, z ⊓ f i
  have l : (⨆ i, f i) ≤ t ⊔ zᶜ := iSup_le fun i =>
    (parts hz (f i)).ge.trans (sup_le_sup (le_iSup (fun j => z ⊓ f j) i) inf_le_left)
  refine le_antisymm ((inf_le_inf_left z l).trans ?_)
    (iSup_le fun i => inf_le_inf_left _ (le_iSup f i))
  rw [dist hz,dis,sup_bot_eq]
  exact inf_le_right

/-- A greedy recursion with no regularity or successor-index assumption. -/
theorem transfinitePack {I : Type u} [LinearOrder I] [WellFoundedLT I] (f : I → P) (q : P)
    (o : ∀ i j, i ≠ j → f i ≤ (f j)ᶜ)
    (step : ∀ i (g : {j // j < i} → P), (∀ j, g j ≤ q) →
      (∀ j, f j.val ≈ₚ g j) → (∀ j k, j ≠ k → g j ≤ (g k)ᶜ) →
      Emb (f i) (q ⊓ (⨆ j, g j)ᶜ)) : Emb (⨆ i, f i) q := by
  classical
  let H := fun (i : I) (r : ∀ j, j < i → P) =>
    q ⊓ (⨆ j : {j // j < i}, r j j.property)ᶜ
  let F := fun (i : I) (r : ∀ j, j < i → P) =>
    if e : Emb (f i) (H i r) then e.choose else ⊥
  let wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
  let g := wf.fix (C := fun _ => P) F
  have bound : ∀ i, g i ≤ H i (fun j _ => g j) := by
    intro i
    change wf.fix F i ≤ _
    rw [wf.fix_eq]
    unfold F
    split
    · next e => exact e.choose_spec.1
    · exact bot_le
  have le : ∀ i, g i ≤ q := fun i => (bound i).trans inf_le_left
  have before : ∀ i j, i < j → g j ≤ (g i)ᶜ := fun i j h =>
    (bound j).trans (inf_le_right.trans
      (anti (le_iSup (fun k : {k // k < j} => g k) ⟨i,h⟩)))
  have sep : ∀ i j, i ≠ j → g i ≤ (g j)ᶜ := by
    intro i j n
    rcases lt_or_gt_of_ne n with h | h
    · exact flip (before i j h)
    · exact before j i h
  have eq : ∀ i, f i ≈ₚ g i := by
    intro i
    induction i using wf.induction with
    | h i ih =>
      have e := step i (fun j => g j) (fun j => le j) (fun j => ih j j.property)
        (fun j k n => sep j k (fun a => n (Subtype.ext a)))
      change f i ≈ₚ wf.fix F i
      rw [wf.fix_eq]
      unfold F
      rw [dif_pos e]
      exact e.choose_spec.2
  exact ⟨_,iSup_le le,Geometry.sum f g eq o sep⟩

open Cardinal

def Cover (p : P) {I : Type u} (f : I → P) :=
  (∀ i, SigmaP (f i)) ∧ (∀ i j, i ≠ j → f i ≤ (f j)ᶜ) ∧ (⨆ i, f i) = p

theorem shortCover {I : Type u} {q s w : P} (hw : central w)
    (g : I → P) (sg : ∀ i, SigmaP (g i)) (og : ∀ i j, i ≠ j → g i ≤ (g j)ᶜ)
    (sq : (⨆ i, g i) = s) (l : s ≤ q) (st : SigmaP (w ⊓ (q ⊓ sᶜ))) :
    ∃ f : Option I → P, Cover (w ⊓ q) f := by
  let f : Option I → P := fun i => match i with
    | none => w ⊓ (q ⊓ sᶜ)
    | some j => w ⊓ g j
  have le : ∀ i, g i ≤ s := fun i => (le_iSup g i).trans_eq sq
  have o : ∀ i, f (some i) ≤ (f none)ᶜ :=
    fun i => inf_le_right.trans ((le i).trans (flip (inf_le_right.trans inf_le_right)))
  refine ⟨f,?_,?_,?_⟩
  · rintro (_|i)
    · exact st
    · exact sigmaEmbBelow (sg i) (embLe inf_le_right)
  · rintro (_|i) (_|j) n
    · exact (n rfl).elim
    · exact flip (o j)
    · exact o i
    · exact inf_le_right.trans ((og i j (fun e => n (congrArg some e))).trans (anti inf_le_right))
  · have eq : (⨆ i, f i) = (⨆ i, w ⊓ g i) ⊔ w ⊓ (q ⊓ sᶜ) := by
      refine le_antisymm (iSup_le ?_) (sup_le (iSup_le fun i => le_iSup f (some i)) (le_iSup f none))
      rintro (_|i)
      · exact le_sup_right
      · exact (le_iSup (fun j => w ⊓ g j) i).trans le_sup_left
    rw [eq,← cutSum hw,sq,← dist hw,diff l]

theorem smallPrefix {κ : Cardinal.{u}} (large : ℵ₀ < κ) (i : κ.ord.toType) :
    #(Option {j // j < i}) < κ := by
  have l : #{j // j < i} < κ := by
    rw [Ordinal.card_typein]
    exact Cardinal.lt_ord.mp (Ordinal.typein_lt_self i)
  let a := max ℵ₀ #{j // j < i}
  have ha : a < κ := max_lt large l
  rw [Cardinal.mk_option]
  exact (add_le_add (le_max_right _ _) le_rfl : #{j // j < i} + 1 ≤ a + 1).trans_lt
    ((Cardinal.add_one_eq (show ℵ₀ ≤ a from le_max_left _ _)).trans_lt ha)

def Sizes (d : P) : Set Cardinal.{u} :=
  {κ | ∃ p ≤ d, A.mem p ∧ p ≠ ⊥ ∧ ∃ (I : Type u) (f : I → P), #I = κ ∧ Cover p f}

/-- Embed the entire minimal diagonal u into either of its full-support
pieces. This avoids monotonicity of the covering cardinal under compression. -/
theorem minimalPack (stable : Stable P) {d u₀ q : P} {κ : Cardinal.{u}}
    (minim : ∀ k ∈ Sizes A d, ¬ k < κ)
    (f : κ.ord.toType → P) (cov : Cover u₀ f)
    (qd : q ≤ d) (aq : A.mem q) (lq : Large q) (cq : c q = c u₀) :
    Emb u₀ q := by
  obtain ⟨sf,o,total⟩ := cov
  have suppf : ∀ i, c (f i) ≤ c q :=
    fun i => (cMono ((le_iSup f i).trans_eq total)).trans_eq cq.symm
  rw [← total]
  rcases le_or_gt κ ℵ₀ with small | large
  · haveI : Countable κ.ord.toType := Cardinal.mk_le_aleph0_iff.mp (by
      rw [Cardinal.mk_toType,Cardinal.card_ord]; exact small)
    exact countablePack stable lq f o (fun i => sigmaIntoLarge stable (sf i) lq (suppf i))
  apply transfinitePack f q o
  intro i g hg eg og
  by_contra bad
  obtain ⟨w,hw,nw,l,k⟩ := failedComparison bad
  have nz := cutNZ hw nw (l.trans (suppf i))
  have st := sigmaEmbBelow (sf i) (embTrans k (embLe inf_le_right))
  obtain ⟨t,ct⟩ := shortCover hw g (fun j => sigmaEmbBelow (sf j.val) (embEq (sym (eg j))))
    og rfl (iSup_le hg) st
  exact minim _ ⟨_,inf_le_right.trans qd,A.inf (A.center hw) aq,nz,_,t,rfl,ct⟩
    (smallPrefix large i)

theorem infiniteLocalPairing (stable : Stable P) (dense : SigmaDense P) : InfiniteLocal A := by
  intro d ad nd nf
  have nonempty : (Sizes A d).Nonempty := by
    obtain ⟨I,f,sf,_,o,e⟩ := decompose d SigmaP (fun b _ nb => dense b nb)
    exact ⟨#I,d,le_rfl,ad,nd,I,f,rfl,sf,o,e⟩
  let κ := Cardinal.lt_wf.min (Sizes A d) nonempty
  have minim : ∀ k ∈ Sizes A d, ¬ k < κ :=
    fun _ hk => Cardinal.lt_wf.not_lt_min _ nonempty hk
  obtain ⟨a,ha,aa,na,I,f,card,sf,o,total⟩ :=
    (show κ ∈ Sizes A d from Cardinal.lt_wf.min_mem _ nonempty)
  obtain ⟨e⟩ := Cardinal.eq.mp (show #κ.ord.toType = #I by
    rw [Cardinal.mk_toType,Cardinal.card_ord,card])
  have cover : Cover a (fun i => f (e i)) :=
    ⟨fun i => sf _,fun i j n => o _ _ (fun h => n (e.injective h)),e.iSup_comp.trans total⟩
  have df : Diffuse A a := fun x hx ax nx ab => nf x (hx.trans ha) ax nx (abFinite ab)
  obtain ⟨p,hp,q,hq,ap,aq,op,_,cp,cq⟩ := fullSplit A aa df
  have lg : ∀ x ≤ a, A.mem x → Large x := fun x hx ax z hz nz l =>
    nf _ (inf_le_right.trans (hx.trans ha)) (A.inf (A.center hz) ax) (cutNZ hz nz l)
  have ep := minimalPack A stable minim _ cover (hp.trans ha) ap (lg p hp ap) cp
  have eq := minimalPack A stable minim _ cover (hq.trans ha) aq (lg q hq aq) cq
  have np : p ≠ ⊥ := fun z => na (cZero (cp.symm.trans (by rw [z,cBot])))
  exact ⟨p,hp.trans ha,q,hq.trans ha,ap,aq,np,op,
    bernstein (embTrans (embLe hp) eq) (embTrans (embLe hq) ep)⟩

theorem residualCorner (stable : Stable P) (dense : SigmaDense P) {r : P} (ar : A.mem r) :
    Abelian r ↔ ¬ Pair A r :=
  residual A (finiteLocalPairing A) (infiniteLocalPairing A stable dense) ar

theorem maximalPartition (stable : Stable P) (dense : SigmaDense P)
    {s : Set (P × P)} (m : MaxPairs A s) :
    Partition A (LeftSum s) (RightSum s) (LeftSum s ⊔ RightSum s)ᶜ :=
  partitionOfMaximal A (finiteLocalPairing A) (infiniteLocalPairing A stable dense) m

theorem masaHalving (stable : Stable P) (dense : SigmaDense P) (lp : Large (⊤ : P)) :
    ∃ f : P, A.mem f ∧ f ≈ₚ ⊤ ∧ (⊤ : P) ≈ₚ fᶜ := by
  obtain ⟨s,m⟩ := maximalPairs A
  have h := maximalPartition A stable dense m
  obtain ⟨_,e,t⟩ := largeHalving A stable lp h
  let x := LeftSum s
  let y := RightSum s
  let r := (x ⊔ y)ᶜ
  have all : (x ⊔ r) ⊔ y = ⊤ := by
    rw [sup_right_comm]
    simpa only [top_inf_eq] using diff (show x ⊔ y ≤ ⊤ from le_top)
  have equal : y = (x ⊔ r)ᶜ := by
    have o : x ⊔ r ≤ yᶜ := sup_le h.xy (anti le_sup_right)
    have eq := cancel (flip o)
    rwa [sup_comm,all,top_inf_eq,eq_comm] at eq
  exact ⟨_,A.sup h.ax h.ar,e,equal ▸ t⟩

theorem twoThirdCopies (stable : Stable P) (dense : SigmaDense P)
    (B : Copies P M) (no : NoI2 M) :
    ∃ f g, A.mem f ∧ A.mem g ∧ f ≤ gᶜ ∧ f ⊔ g = ⊤ ∧ Third B f ∧ Third B g :=
  partitionThird A B no (finiteLocalPairing A) (infiniteLocalPairing A stable dense)

end EMG.Corners
