import EffectiveMackeyGleason.Spectral
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace EMG.FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

abbrev Orbit (X : Type*) := Fin 32 → X
abbrev Axes (X : Type*) := Orbit X × Orbit X

def fixed (x : X) : Orbit X := fun _ => x
def mean (g : X → ℝ) (a : Orbit X) := (∑ i, g (a i))/32
def diff (g : X → ℝ) (a : Axes X) := mean g a.1 - mean g a.2

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem fixed_mean (g : X → ℝ) (x : X) : mean g (fixed x) = g x := by
  unfold mean fixed
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

/-- Relabelling signs separately permits a fixed coordinate reflection,
but not a sign depending on the spectral parameter. -/
def Pair (S : Spectrum X) (a b c : Orbit X) :=
  ∃ σ τ : Equiv.Perm (Fin 32), ∀ i, S.proj (a i) ∧ S.proj (b (σ i)) ∧
    S.orth (a i) (b (σ i)) ∧ a i+b (σ i) = c (τ i)

theorem pair (d : Data S g B ε) {a b c : Orbit X} (h : Pair S a b c) :
    |mean g a + mean g b - mean g c| ≤ ε := by
  obtain ⟨σ,τ,h⟩ := h
  have aux (i) : |g (a i)+g (b (σ i))-g (c (τ i))| ≤ ε := by
    obtain ⟨u,v,w,e⟩ := h i
    have t := d.add _ _ u v w
    unfold defect at t
    rw [e,abs_le] at t
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have z := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => aux i))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp σ (fun i => g (b i)),
    Equiv.sum_comp τ (fun i => g (c i)),Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,abs_le] at z
  push_cast at z
  unfold mean
  rw [abs_le]
  constructor <;> linarith

def Mix (S : Spectrum X) (a b m : Orbit X) :=
  ∃ t, Pair S a b t ∧ Pair S m m t

def Change (S : Spectrum X) (a b : Axes X) :=
  ∃ m, Mix S a.1 b.2 m ∧ Mix S b.1 a.2 m

theorem mix (d : Data S g B ε) {a b m : Orbit X} (h : Mix S a b m) :
    |mean g a + mean g b - 2*mean g m| ≤ 2*ε := by
  obtain ⟨t,u,v⟩ := h
  have l := abs_le.mp (pair d u)
  have r := abs_le.mp (pair d v)
  rw [abs_le]
  constructor <;> linarith

variable {a b c t : Axes X}

theorem change_axes (d : Data S g B ε) (h : Change S a b) :
    |diff g a - diff g b| ≤ 4*ε := by
  obtain ⟨m,u,v⟩ := h
  have l := abs_le.mp (mix d u)
  have r := abs_le.mp (mix d v)
  unfold diff
  rw [abs_le]
  constructor <;> linarith

def Split (S : Spectrum X) (a b c : Axes X) :=
  Pair S a.1 b.1 c.1 ∧ Pair S a.2 b.2 c.2

theorem split_axes (d : Data S g B ε) (h : Split S a b c) :
    |diff g a + diff g b - diff g c| ≤ 2*ε := by
  have l := abs_le.mp (pair d h.1)
  have r := abs_le.mp (pair d h.2)
  unfold diff
  rw [abs_le]
  constructor <;> linarith

def Complement (S : Spectrum X) (a b t : Axes X) :=
  ∃ k u, Split S a b u ∧ Split S t (k,k) u

theorem complement (d : Data S g B ε) (h : Complement S a b t) :
    |diff g a + diff g b - diff g t| ≤ 4*ε := by
  obtain ⟨k,u,v,w⟩ := h
  have l := abs_le.mp (split_axes d v)
  have r := abs_le.mp (split_axes d w)
  simp only [diff,sub_self,add_zero] at r
  unfold diff at l ⊢
  rw [abs_le]
  constructor <;> linarith

/-- Two orthogonal bases with a common two-dimensional remainder. -/
def Frame (S : Spectrum X) (a b c t : Axes X) :=
  ∃ x y z u, Change S a x ∧ Change S b y ∧ Change S c z ∧
    Split S x y u ∧ Complement S u z t

theorem frame (d : Data S g B ε) (h : Frame S a b c t) :
    |diff g a + diff g b + diff g c - diff g t| ≤ 18*ε := by
  obtain ⟨x,y,z,u,hx,hy,hz,hu,ht⟩ := h
  have i := abs_le.mp (change_axes d hx)
  have j := abs_le.mp (change_axes d hy)
  have k := abs_le.mp (change_axes d hz)
  have l := abs_le.mp (split_axes d hu)
  have m := abs_le.mp (complement d ht)
  rw [abs_le]
  constructor <;> linarith only [i,j,k,l,m]

def Low (S : Spectrum X) (a b : Axes X) :=
  ∃ c t, Frame S a a c t ∧ Complement S b c t

def High (S : Spectrum X) (a b t : Axes X) :=
  ∃ c, Frame S c c b t ∧ Complement S a c t

theorem low (d : Data S g B ε) (h : Low S a b) :
    |2*diff g a - diff g b| ≤ 22*ε := by
  obtain ⟨c,t,u,v⟩ := h
  have l := abs_le.mp (frame d u)
  have r := abs_le.mp (complement d v)
  rw [abs_le]
  constructor <;> linarith

theorem high (d : Data S g B ε) (h : High S a b t) :
    |2*diff g a - diff g t - diff g b| ≤ 26*ε := by
  obtain ⟨c,u,v⟩ := h
  have l := abs_le.mp (frame d u)
  have r := abs_le.mp (complement d v)
  rw [abs_le]
  constructor <;> linarith

def Digit (S : Spectrum X) (a b t : Axes X) :=
  ∃ l h u v, Low S l u ∧ High S h v t ∧ Split S l h a ∧ Split S u v b

theorem digit (d : Data S g B ε) (h : Digit S a b t) :
    |2*diff g a - diff g t - diff g b| ≤ 56*ε := by
  obtain ⟨l,h,u,v,hl,hh,ha,hb⟩ := h
  have i := abs_le.mp (low d hl)
  have j := abs_le.mp (high d hh)
  have m := abs_le.mp (split_axes d ha)
  have n := abs_le.mp (split_axes d hb)
  rw [abs_le]
  constructor <;> linarith only [i,j,m,n,d.error_nonneg]

/-- Recover a ray by inserting the fourth direction between the two axes. -/
def Restore (S : Spectrum X) (p q : Orbit X) (a t : Axes X) :=
  ∃ l r k b u, Change S (p,l) (a.1,k) ∧ Change S (r,q) (k,a.2) ∧
    Change S (r,l) b ∧ Complement S a b t ∧ Pair S p q u ∧ Pair S t.1 t.2 u

theorem restore (d : Data S g B ε) {p q : Orbit X} (h : Restore S p q a t) :
    |mean g p - mean g t.2 - diff g a| ≤ 9*ε := by
  obtain ⟨l,r,k,b,u,hl,hr,hk,hb,hp,ht⟩ := h
  have i := abs_le.mp (change_axes d hl)
  have j := abs_le.mp (change_axes d hr)
  have m := abs_le.mp (change_axes d hk)
  have n := abs_le.mp (complement d hb)
  have s := abs_le.mp (pair d hp)
  have v := abs_le.mp (pair d ht)
  simp only [diff] at i j m n ⊢
  rw [abs_le]
  constructor <;> linarith only [i,j,m,n,s,v]

end EMG.FiveAxes
