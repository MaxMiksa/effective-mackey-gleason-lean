import EffectiveMackeyGleason.TailAxes
import EffectiveMackeyGleason.FiveAxesEven

noncomputable section
namespace EMG.Tail
open FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

/-- The two digits are complementary on the second coordinate. -/
structure BinaryPath (S : Spectrum X) (p : Orbit X) where
  axes : ℕ → Axes X
  proj : ∀ n i, S.proj ((axes n).1 i) ∧ S.proj ((axes n).2 i)
  first : X
  second : X
  snd_proj : S.proj second
  other : Orbit X
  start : Restore S p other (axes 0) (fixed first,fixed second)
  bit : ℕ → X
  step : ∀ n, ∃ l r s, Step S (axes n) (axes (n+1)) (fixed l,fixed r) ∧
    S.proj l ∧ S.proj r ∧ S.proj s ∧ S.orth r s ∧ r+s = second ∧
    S.orth l s ∧ l+s = bit n

variable {p : Orbit X}

def binaryScore (g : X → ℝ) (a : BinaryPath S p) (n : ℕ) := diff g (a.axes n) + g a.second

theorem binaryStart (d : Data S g B ε) (a : BinaryPath S p) :
    |mean g p - binaryScore g a 0| ≤ 9*ε := by
  have h := restore d a.start
  simp only [fixed_mean,abs_le] at h
  unfold binaryScore
  rw [abs_le]
  constructor <;> linarith

theorem binaryScore_bound (d : Data S g B ε) (a : BinaryPath S p) (n : ℕ) :
    |binaryScore g a n| ≤ 3*B := by
  have u := abs_le.mp (orbit_bound d (p:=(a.axes n).1) (fun i => (a.proj n i).1))
  have v := abs_le.mp (orbit_bound d (p:=(a.axes n).2) (fun i => (a.proj n i).2))
  have w := abs_le.mp (d.bound _ a.snd_proj)
  unfold binaryScore diff
  rw [abs_le]
  constructor <;> linarith

theorem binaryScore_step (d : Data S g B ε) (a : BinaryPath S p) (n : ℕ) :
    |2*binaryScore g a n-binaryScore g a (n+1)-g (a.bit n)| ≤ 42*ε := by
  obtain ⟨l,r,s,t,hl,hr,hs,o,e,u,v⟩ := a.step n
  have k := step d t
  simp only [diff,fixed_mean,abs_le] at k
  have i := d.add _ _ hr hs o
  have j := d.add _ _ hl hs u
  unfold defect at i j
  rw [e,abs_le] at i
  rw [v,abs_le] at j
  unfold binaryScore diff
  rw [abs_le]
  constructor <;> linarith only [i,j,k]

/-- All layers share the same digit position; no choice of signs on
individual spectral pieces is involved. -/
inductive Layers (S : Spectrum X) : ℕ → Orbit X → (ℕ → X) → Prop where
  | fixed_part (x : X) (h : S.proj x) : Layers S 0 (fixed x) (fun _ => x)
  | add {n : ℕ} {p q r : Orbit X} {f t : ℕ → X}
      (prev : Layers S n p f) (a : BinaryPath S q) (join : Pair S p q r)
      (bits : ∀ j, Pair S (fixed (f j)) (fixed (a.bit j)) (fixed (t j))) :
      Layers S (n+1) r t

theorem layers (d : Data S g B ε) {n : ℕ} {p : Orbit X} {f : ℕ → X}
    (h : Layers S n p f) :
    ∃ w : ℕ → ℝ, |mean g p-w 0| ≤ 10*n*ε ∧
      (∀ j, |w j| ≤ (1+3*n)*B) ∧
      ∀ j, |2*w j-w (j+1)-g (f j)| ≤ 43*n*ε := by
  induction h with
  | fixed_part x hx =>
    refine ⟨fun _ => g x,by simp [fixed_mean],fun _ => by simpa using d.bound _ hx,?_⟩
    intro j
    simp only [Nat.cast_zero,mul_zero,zero_mul]
    rw [show 2*g x-g x-g x = 0 by ring,abs_zero]
  | @add n p q r f t prev a join bits ih =>
    obtain ⟨w,u,v,b⟩ := ih
    refine ⟨fun j => w j + binaryScore g a j,?_,?_,?_⟩
    · have i := abs_le.mp (pair d join)
      have k := abs_le.mp (binaryStart d a)
      rw [abs_le] at u ⊢
      push_cast
      constructor <;> linarith only [i,k,u]
    · intro j
      have i := abs_le.mp (v j)
      have k := abs_le.mp (binaryScore_bound d a j)
      rw [abs_le]
      push_cast
      constructor <;> linarith only [i,k]
    · intro j
      have i := abs_le.mp (pair d (bits j))
      simp only [fixed_mean] at i
      have k := abs_le.mp (binaryScore_step d a j)
      have m := abs_le.mp (b j)
      rw [abs_le]
      push_cast
      constructor <;> linarith only [i,k,m]

/-- A single balanced correction on the whole diagonal compares the
binary projections with an arbitrary mesh in that same diagonal. -/
theorem diagonal (d : Data S g B ε) {n : ℕ} {r : Orbit X} {f : ℕ → X}
    (h : Layers S n r f) {x : X} (expansion : HasSum (fun j => weight j • f j) x)
    (L : X →L[ℝ] ℝ) (u : ℝ) (y : X)
    (comparison : ∀ j, |g (f j)-u-2*L (f j-y)| ≤ 36*ε) :
    |mean g r-u-2*L (x-y)| ≤ (53*n+36)*ε := by
  obtain ⟨w,init,b,step⟩ := layers d h
  have diff_sum : HasSum (fun j => weight j * L (f j-y)) (L (x-y)) := by
    simpa only [Function.comp_apply,map_sub,map_smul,smul_eq_mul,mul_sub,one_mul] using
      (expansion.map L L.continuous).sub (weight_sum.mul_right (L y))
  have total : HasSum (fun j => weight j *
      (2*w j-w (j+1)-u-2*L (f j-y))) (w 0-u-2*L (x-y)) := by
    have t := ((telescope w b).sub (weight_sum.mul_right u)).sub
      (diff_sum.mul_left 2)
    rw [one_mul] at t
    convert t using 1
    funext j
    ring
  have v := total.norm_le_of_bounded (weight_sum.mul_right ((43*n+36)*ε)) (by
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg j)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
    have i := abs_le.mp (comparison j)
    have s := abs_le.mp (step j)
    rw [abs_le]
    constructor <;> linarith only [i,s])
  rw [Real.norm_eq_abs,one_mul,abs_le] at v
  rw [abs_le] at init ⊢
  constructor <;> linarith only [init,v]

end EMG.Tail
