import EffectiveMackeyGleason.Spectral
import Mathlib.Tactic.Module
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace EMG.Tail
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

/-- Two decompositions of the same projection, with one invisible summand. -/
def Exchange (S : Spectrum X) (N : X → Prop) (p q r : X) :=
  S.proj p ∧ S.proj q ∧ S.proj r ∧ S.orth q r ∧
    ∃ t, S.proj t ∧ N t ∧ S.orth p t ∧ p+t = q+r

def Cancel (S : Spectrum X) (N : X → Prop) (p q : X) :=
  S.proj p ∧ S.proj q ∧ S.orth p q ∧
    ∃ a b, S.proj a ∧ S.proj b ∧ S.orth a b ∧ N a ∧ N b ∧ p+q = a+b

def mid (x y : Y) := (2:ℝ)⁻¹ • (x+y)

/-- Only the half columns require a common orthogonal cancellation.
The temporary cancelling projection is not required to be a column. -/
structure Chart (S : Spectrum X) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  null : X → Prop
  half : Y → X → Prop
  full : Y → X → Prop
  proj : ∀ {x p}, half x p → S.proj p
  exists_half : ∀ x, ‖x‖ ≤ 1 → ∃ p, half x p
  zero : ∀ {p}, half 0 p → null p
  flip : X → X
  neg : ∀ {x p}, half x p → half (-x) (flip p)
  common : ∀ {x p q}, half x p → half x q →
    ∃ r, Cancel S null p r ∧ Cancel S null q r
  extend : ∀ {x p}, half x p → ∀ y, ‖y‖ ≤ 1 →
    ∃ q r, half y q ∧ full (mid x y) r ∧ Exchange S null r p q
  rotate : ∀ {x y p}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → full (mid x y) p →
    ∃ q r, half x q ∧ half y r ∧ Exchange S null p q r

structure Values (C : Chart S Y) (g : X → ℝ) (B ε : ℝ) : Prop where
  data : Data S g B ε
  zero : ∀ p, S.proj p → C.null p → g p = 0
  neg : ∀ p, S.proj p → g (C.flip p) = -g p

variable {C : Chart S Y} {p q r : X} {x y : Y}

theorem exchange (d : Values C g B ε) (h : Exchange S C.null p q r) :
    |g p-g q-g r| ≤ 2*ε := by
  obtain ⟨a,b,c,o,t,ht,z,u,e⟩ := h
  have i := d.data.add _ _ a ht u
  have j := d.data.add _ _ b c o
  unfold defect at i j
  rw [d.zero t ht z,e,abs_le] at i
  rw [abs_le] at j ⊢
  constructor <;> linarith

theorem cancellation (d : Values C g B ε) (h : Cancel S C.null p q) :
    |g p + g q| ≤ 2*ε := by
  obtain ⟨hp,hq,o,a,b,ha,hb,u,v,w,e⟩ := h
  have l := d.data.add p q hp hq o
  have r := d.data.add a b ha hb u
  unfold defect at l r
  rw [e] at l
  rw [d.zero a ha v,d.zero b hb w] at r
  rw [abs_le] at l r ⊢
  constructor <;> linarith

theorem diameter (d : Values C g B ε) (a : C.half x p) (b : C.half x q) :
    |g p-g q| ≤ 4*ε := by
  obtain ⟨r,u,v⟩ := C.common a b
  have l := abs_le.mp (cancellation d u)
  have t := abs_le.mp (cancellation d v)
  rw [abs_le]
  constructor <;> linarith

def upper (C : Chart S Y) (g : X → ℝ) (x : Y) := sSup (g '' {p | C.half x p})
def center (C : Chart S Y) (g : X → ℝ) (x : Y) := (upper C g x - upper C g (-x))/2

theorem center_neg (C : Chart S Y) (g : X → ℝ) (x : Y) :
    center C g (-x) = -center C g x := by simp [center]; ring

theorem center_zero (C : Chart S Y) (g : X → ℝ) : center C g 0 = 0 := by simp [center]

theorem upper_le (a : C.half x p) {b : ℝ} (h : ∀ q, C.half x q → g q ≤ b) :
    upper C g x ≤ b := by
  refine csSup_le (s := g '' {q | C.half x q}) ⟨g p,p,a,rfl⟩ ?_
  rintro _ ⟨q,hq,rfl⟩
  exact h q hq

theorem le_upper (d : Values C g B ε) (a : C.half x p) : g p ≤ upper C g x := by
  apply le_csSup _ (show g p ∈ g '' {p | C.half x p} from ⟨p,a,rfl⟩)
  refine ⟨B,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact (abs_le.mp (d.data.bound q (C.proj hq))).2

theorem center_error (d : Values C g B ε) (a : C.half x p) :
    |g p-center C g x| ≤ 2*ε := by
  have step {y : Y} {r : X} (h : C.half y r) : g r-center C g y ≤ 2*ε := by
    have u : upper C g (-y) ≤ 4*ε - g r := by
      apply upper_le (C.neg h)
      intro q hq
      have v := (abs_le.mp (diameter d hq (C.neg h))).2
      rw [d.neg r (C.proj h)] at v
      linarith
    unfold center
    linarith [le_upper d h]
  have t := step (C.neg a)
  rw [d.neg p (C.proj a),center_neg] at t
  exact abs_le.mpr ⟨by linarith,step a⟩


theorem rescale (d : Values C g B ε) (hx : ‖x‖ ≤ 1) (h : C.half x p) :
    ∃ r, C.full x r ∧ |2*g p-g r| ≤ 6*ε := by
  obtain ⟨q,r,a,b,c⟩ := C.extend h x hx
  rw [show mid x x = x by unfold mid; module] at b
  have i := abs_le.mp (diameter d h a)
  have j := abs_le.mp (exchange d c)
  exact ⟨r,b,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem descend (d : Values C g B ε) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hp : C.full (mid x y) p) :
    ∃ q r, C.full x q ∧ C.full y r ∧ |g p-(g q+g r)/2| ≤ 8*ε := by
  obtain ⟨u,v,a,b,c⟩ := C.rotate hx hy hp
  obtain ⟨q,hq,i⟩ := rescale d hx a
  obtain ⟨r,hr,j⟩ := rescale d hy b
  have k := abs_le.mp (exchange d c)
  rw [abs_le] at i j
  exact ⟨q,r,hq,hr,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem last_pair (d : Values C g B ε) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hp : C.full (mid x y) p) :
    |g p-center C g x-center C g y| ≤ 6*ε := by
  obtain ⟨u,v,a,b,c⟩ := C.rotate hx hy hp
  have i := abs_le.mp (center_error d a)
  have j := abs_le.mp (center_error d b)
  have k := abs_le.mp (exchange d c)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end EMG.Tail
