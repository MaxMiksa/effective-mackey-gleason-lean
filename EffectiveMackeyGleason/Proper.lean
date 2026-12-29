import EffectiveMackeyGleason.Replication

noncomputable section
namespace EMG
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → ℝ} {B u : ℝ}

def Contractive (L : X →ₗ[ℝ] X) := ∀ x, ‖L x‖ ≤ ‖x‖

theorem growth_comp (hb : 0 ≤ B) (g : Growth F B)
    {L : X →ₗ[ℝ] X} (c : Contractive L) : Growth (F ∘ L) B :=
  fun x => (g _).trans (mul_le_mul_of_nonneg_left (c x) hb)

theorem homog_comp (h : Homog F) (L : X →ₗ[ℝ] X) : Homog (F ∘ L) := by
  intro t x
  simp only [Function.comp_apply, map_smul, h t]

def CopiesAvailable (F : X → ℝ) (T u : ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ n : ℕ, 3 ≤ n →
    ∃ (block : ℝ) (r : Fin (n+1) → ℝ), r 0 = defect F x y ∧
      (∀ i, ∃ a b common : ℝ, CornerTest a common u ∧ CornerTest b common u ∧
        |a-r i/4| ≤ 8*u ∧ |b-r 0/4| ≤ 8*u) ∧
      |block - ∑ i, r i| ≤ 8*((n:ℝ)+2)*u ∧ |block| ≤ T

omit [NormedSpace ℝ X] in
theorem copies_bound {T : ℝ} (hu : 0 ≤ u) (w : CopiesAvailable F T u) : OnBall F (256*u) :=
  fun x y hx hy => infinite_support hu (by
    intro n hn
    obtain ⟨B,r,base,h,add,total⟩ := w x y hx hy n hn
    refine ⟨B,r,base,fun i => ?_,add,total⟩
    obtain ⟨_,_,_,l,k,a,b⟩ := h i
    rw [← base]
    exact copy_defect (corner_bound l) (corner_bound k) a b)

structure ProperInput (F : X → ℝ) (u : ℝ) where
  left : X →ₗ[ℝ] X
  right : X →ₗ[ℝ] X
  off : X →ₗ[ℝ] X
  lc : Contractive left
  rc : Contractive right
  oc : Contractive off
  T : ℝ
  lcopy : CopiesAvailable (F ∘ left) T u
  rcopy : CopiesAvailable (F ∘ right) T u
  column : Fin 2 → X → ℝ
  ccopy : ∀ i, CopiesAvailable (column i) T u
  rows : ∀ x, ∃ a b c d r s : ℝ,
    |F (off x)-a-b| ≤ 8*u*‖x‖ ∧
    |a-c-d| ≤ 256*u*‖x‖ ∧ |b-r-s| ≤ 256*u*‖x‖ ∧
    |column 0 x-c-r| ≤ 256*u*‖x‖ ∧ |column 1 x-d-s| ≤ 256*u*‖x‖
  digits : ∀ x, ‖x‖ ≤ 1 → Nonempty (DigitPath F (F ∘ left) (F ∘ right) (F ∘ off) u x)

theorem fixed_columns (w : ProperInput F u) :
    Growth (fun x => F (w.off x) - ∑ i, w.column i x) ((8+4*256)*u) := by
  intro x
  obtain ⟨a,b,c,d,r,s,h,i,j,k,l⟩ := w.rows x
  simp only [Fin.sum_univ_two, abs_le] at *
  constructor <;> linarith

theorem proper_images (h : Homog F) (hb : 0 ≤ B) (g : Growth F B)
    (hu : 0 ≤ u) (w : ProperInput F u) : Nonempty (Images F u) := by
  have al := copies_bound hu w.lcopy
  have ar := copies_bound hu w.rcopy
  have ao : OnBall (F ∘ w.off) (2^20*u) :=
    rectangle w.column hu (by decide) (by
      intro x
      exact (fixed_columns w x).trans (mul_le_mul_of_nonneg_right
        (by linarith) (norm_nonneg _))) (fun i => copies_bound hu (w.ccopy i))
  refine ⟨⟨w.left,w.right,w.off,al,ar,ao,?_⟩⟩
  let H := fun x => F x - F (w.left x) - F (w.right x) - F (w.off x)
  have hh : Homog H := by
    intro t x
    simp only [H,map_smul,h t,mul_sub]
  apply ball_growth hh
  intro x hx
  have widen (f : X → ℝ) (a : OnBall f (256*u)) : OnBall f (2^20*u) :=
    fun p q hp hq => (a p q hp hq).trans (by linarith)
  exact path_bound hb hu g (growth_comp hb g w.lc) (growth_comp hb g w.rc)
    (growth_comp hb g w.oc) (homog_comp h _) (homog_comp h _) (homog_comp h _)
    (widen _ al) (widen _ ar) ao (w.digits x hx).some

theorem proper_lift (h : Homog F) (hb : 0 ≤ B) (g : Growth F B)
    (hu : 0 ≤ u) (w : ProperInput F u) : MaxBound F (2^30*u) :=
  rescale h (infinite_bound hu (proper_images h hb g hu w).some)

end EMG
