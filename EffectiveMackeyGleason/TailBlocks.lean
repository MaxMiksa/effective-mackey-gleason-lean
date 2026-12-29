import EffectiveMackeyGleason.TailTables
import EffectiveMackeyGleason.TailMesh

noncomputable section
namespace EMG.Tail
open FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε R : ℝ} {m n : ℕ}

/-- Each block uses its own complementary plane, while the two
comparisons inside a block use exactly the same correction. -/
structure Block (S : Spectrum X) (g : X → ℝ) (B ε R : ℝ) (q : Orbit X)
    (t : Fin m → X) where
  path : BinaryPath S q
  p : X
  reflected : X
  orbit : Reflections q p reflected
  E : X
  x : X
  L : X →L[ℝ] ℝ
  bits : ∀ j, Signed S g ε L E (path.bit j)
  h : Fin m → X
  grid : Mesh S t h
  threshold : ∀ i, Signed S g ε L E (h i)
  expansion : HasSum (fun j => weight j • path.bit j) x
  small : B/m+2*‖L‖*‖x-avg h‖ ≤ R

inductive Blocks (S : Spectrum X) (g : X → ℝ) (B ε R : ℝ) (m : ℕ) :
    ℕ → Orbit X → (Fin m → X) → Prop where
  | fixed_part (x : X) (h : S.proj x) : Blocks S g B ε R m 0 (fixed x) (fun _ => x)
  | add {n : ℕ} {p q r : Orbit X} {f t u : Fin m → X}
      (prev : Blocks S g B ε R m n p f) (join : Pair S p q r)
      (merge : ∀ i, Pair S (fixed (f i)) (fixed (t i)) (fixed (u i)))
      (block : Block S g B ε R q t) : Blocks S g B ε R m (n+1) r u

theorem Blocks.union (d : Data S g B ε) (hm : 0 < m) {p : Orbit X} {f : Fin m → X}
    (h : Blocks S g B ε R m n p f) : Union S g ε R m n p f := by
  induction h with
  | fixed_part x hx => exact .fixed_part x hx
  | add prev join merge a ih =>
    apply Union.add ih join merge
    rw [FiveAxes.reflection g a.orbit]
    have k := even92 d a.orbit a.path hm a.grid a.bits a.threshold a.expansion le_rfl
    linarith only [k,a.small]

theorem blocks282 (d : Data S g B ε) (hm : 0 < m) (hn : n ≤ 3) (hr : 0 ≤ R)
    {p q : X} {r : Orbit X} {f : Fin m → X}
    (ref : Reflections r p q) (h : Blocks S g B ε R m n r f) :
    |(g p+g q)/2-avg (g ∘ f)| ≤ 282*ε+3*R :=
  even282 d hm hn hr ref (h.union d hm)

theorem common_diagonal (d : Data S g B ε)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Spectrum Y}
    (a : Diagonal S A) {p q : X} {r : Orbit X} {f : ℕ → Y}
    (hf : ∀ j, A.proj (f j)) (hn : n ≤ 3)
    (h : Layers S n r (fun j => a.embed (f j))) (ref : Reflections r p q)
    {x : Y} (expansion : HasSum (fun j => weight j • f j) x)
    (G : Peeling.Grid A.proj) {δ : ℝ} (dist : ‖x-G.mean‖ ≤ δ) :
    |(g p+g q)/2-G.value (g ∘ a.embed)| ≤ 195*ε+(2*B+72*ε)*δ := by
  have t := EMG.Tail.mesh d a hf h ref expansion G dist
  have c : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  linarith only [t,mul_le_mul_of_nonneg_right c d.error_nonneg]

end EMG.Tail
