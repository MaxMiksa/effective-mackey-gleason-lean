import EffectiveMackeyGleason.FiveAxesGrid
import EffectiveMackeyGleason.TailBinary

noncomputable section
namespace EMG.Tail
open FiveAxes
open Peeling (Grid)
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {A : Spectrum Y} {g : X → ℝ} {B ε : ℝ}

/-- A common diagonal permits a single balanced fit for all the blocks. -/
theorem mesh (d : Data S g B ε) (a : Diagonal S A)
    {p q : X} {r : Orbit X} {n : ℕ} {f : ℕ → Y} (hf : ∀ j, A.proj (f j))
    (h : Layers S n r (fun j => a.embed (f j))) (ref : Reflections r p q)
    {x : Y} (expansion : HasSum (fun j => weight j • f j) x)
    (G : Grid A.proj) {δ : ℝ} (dist : ‖x-G.mean‖ ≤ δ) :
    |(g p+g q)/2-G.value (g ∘ a.embed)| ≤ (53*n+36)*ε+(2*B+72*ε)*δ := by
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
  have v := total.norm_le_of_bounded (weight_sum.mul_right ((43*n+36)*ε)) (by
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg j)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
    have i := abs_le.mp (grid_difference k G (f j) (hf j))
    change -(36*ε) ≤ u (f j)-G.value u-2*L (f j-G.mean) ∧ _ at i
    have s : |2*w j-w (j+1)-u (f j)| ≤ 43*n*ε := step j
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

end EMG.Tail
