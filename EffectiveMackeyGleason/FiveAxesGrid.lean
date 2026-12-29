import EffectiveMackeyGleason.FiveAxesEven
import EffectiveMackeyGleason.TightChargeBalanced
import EffectiveMackeyGleason.Peeling

noncomputable section
namespace EMG.FiveAxes
open Peeling (Grid)
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {A : Spectrum Y} {g : X → ℝ} {B ε : ℝ}

/-- All layers share the same digit position; no choice of signs on
individual spectral pieces is involved. -/
inductive Layers (S : Spectrum X) : ℕ → Orbit X → (ℕ → X) → Prop where
  | fixed_part (x : X) (h : S.proj x) : Layers S 0 (fixed x) (fun _ => x)
  | add {n : ℕ} {p q r : Orbit X} {f t : ℕ → X}
      (prev : Layers S n p f) (a : Path S q) (join : Pair S p q r)
      (bits : ∀ j, Pair S (fixed (f j)) (fixed (a.bit j)) (fixed (t j))) :
      Layers S (n+1) r t

theorem layers (d : Data S g B ε) {n : ℕ} {p : Orbit X} {f : ℕ → X}
    (h : Layers S n p f) :
    ∃ w : ℕ → ℝ, |mean g p-w 0| ≤ 10*n*ε ∧
      (∀ j, |w j| ≤ (1+3*n)*B) ∧
      ∀ j, |2*w j-w (j+1)-g (f j)| ≤ 59*n*ε := by
  induction h with
  | fixed_part x hx =>
    refine ⟨fun _ => g x,by simp [fixed_mean],fun _ => by simpa using d.bound _ hx,?_⟩
    intro j
    simp only [Nat.cast_zero,mul_zero,zero_mul]
    rw [show 2*g x-g x-g x = 0 by ring,abs_zero]
  | @add n p q r f t prev a join bits ih =>
    obtain ⟨w,u,v,b⟩ := ih
    refine ⟨fun j => w j + score g a j,?_,?_,?_⟩
    · have i := abs_le.mp (pair d join)
      have k := abs_le.mp (start d a)
      rw [abs_le] at u ⊢
      push_cast
      constructor <;> linarith only [i,k,u]
    · intro j
      have i := abs_le.mp (v j)
      have k := abs_le.mp (score_bound d a j)
      rw [abs_le]
      push_cast
      constructor <;> linarith only [i,k]
    · intro j
      have i := abs_le.mp (pair d (bits j))
      simp only [fixed_mean] at i
      have k := abs_le.mp (score_step d a j)
      have m := abs_le.mp (b j)
      rw [abs_le]
      push_cast
      constructor <;> linarith only [i,k,m]

structure Diagonal (S : Spectrum X) (A : Spectrum Y) where
  embed : Y →L[ℝ] X
  proj : ∀ p, A.proj p → S.proj (embed p)
  orth : ∀ p q, A.proj p → A.proj q → A.orth p q → S.orth (embed p) (embed q)
  refine : Fields.Refinable A
  sums : Charges.OrthogonalSums A

theorem restrict (d : Data S g B ε) (a : Diagonal S A) :
    Data A (g ∘ a.embed) B ε := by
  refine ⟨d.bound_nonneg,d.error_nonneg,by simp [d.zero],
    fun p hp => d.bound _ (a.proj _ hp),?_⟩
  intro p q hp hq o
  simpa only [Function.comp_apply,defect,map_add] using
    d.add _ _ (a.proj _ hp) (a.proj _ hq) (a.orth _ _ hp hq o)

theorem grid_difference {u : Y → ℝ} {L : Y →L[ℝ] ℝ}
    (h : ∀ p q, A.proj p → A.proj q → |(u p-u q)/2-L (p-q)| ≤ 18*ε)
    (G : Grid A.proj) (p : Y) (hp : A.proj p) :
    |u p-G.value u-2*L (p-G.mean)| ≤ 36*ε := by
  let v := fun q => u q - u p + 2*L p
  have e : G.value v = G.value u - u p + 2*L p := by
    simp only [Grid.value,v,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,G.total,one_mul]
  have a := G.fit (μ:=v) (φ:=(2:ℝ) • L) (b:=36*ε) (by
    intro q hq
    have t := h p q hp hq
    rw [map_sub,abs_le] at t
    unfold v
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul,abs_le]
    constructor <;> linarith)
  rw [e,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_le] at a
  rw [map_sub,abs_le]
  constructor <;> linarith

/-- Compare each binary projection directly with the entire mesh.
Balanced correction is used once on their signed difference. -/
theorem mesh (d : Data S g B ε) (a : Diagonal S A)
    {p q : X} {r : Orbit X} {n : ℕ} {f : ℕ → Y} (hf : ∀ j, A.proj (f j))
    (h : Layers S n r (fun j => a.embed (f j))) (ref : Reflections r p q)
    {x : Y} (expansion : HasSum (fun j => weight j • f j) x)
    (G : Grid A.proj) {δ : ℝ} (dist : ‖x-G.mean‖ ≤ δ) :
    |(g p+g q)/2-G.value (g ∘ a.embed)| ≤ (69*n+36)*ε+(2*B+72*ε)*δ := by
  let u := g ∘ a.embed
  obtain ⟨w,init,b,step⟩ := layers d h
  rw [reflection g ref] at init
  have du := restrict d a
  obtain ⟨L,k⟩ := TightCharge.Balanced.fit a.refine a.sums du
  have bound : ‖L‖ ≤ 2*(B/2+18*ε) := by
    apply dual_bound (S:=A) L (by linarith [d.bound_nonneg,d.error_nonneg])
    intro y hy
    have t := k y 0 hy A.zero
    rw [du.zero,sub_zero,sub_zero,abs_le] at t
    have i := abs_le.mp (du.bound y hy)
    rw [abs_le]
    constructor <;> linarith
  have diff_sum : HasSum (fun j => weight j • (f j-G.mean)) (x-G.mean) := by
    simpa only [smul_sub,one_smul] using expansion.sub (weight_sum.smul_const G.mean)
  have total : HasSum (fun j => weight j *
      (2*w j-w (j+1)-G.value u-2*L (f j-G.mean)))
      (w 0-G.value u-2*L (x-G.mean)) := by
    have t := ((telescope w b).sub (weight_sum.mul_right (G.value u))).sub
      ((diff_sum.map L L.continuous).mul_left 2)
    rw [one_mul] at t
    convert t using 1
    funext j
    simp only [Function.comp_apply,map_smul,smul_eq_mul]
    ring
  have v := total.norm_le_of_bounded (weight_sum.mul_right ((59*n+36)*ε)) (by
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg j)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
    have i := abs_le.mp (grid_difference k G (f j) (hf j))
    change -(36*ε) ≤ u (f j)-G.value u-2*L (f j-G.mean) ∧ _ at i
    have s : |2*w j-w (j+1)-u (f j)| ≤ 59*n*ε := step j
    rw [abs_le] at s ⊢
    unfold u at *
    constructor <;> linarith only [i,s])
  rw [Real.norm_eq_abs,one_mul,abs_le] at v
  have e := (L.le_opNorm (x-G.mean)).trans
    (mul_le_mul bound dist (norm_nonneg _) ((norm_nonneg _).trans bound))
  rw [Real.norm_eq_abs,abs_le] at e
  rw [abs_le] at init ⊢
  unfold u at v
  constructor <;> linarith only [init,v,e]

end EMG.FiveAxes
