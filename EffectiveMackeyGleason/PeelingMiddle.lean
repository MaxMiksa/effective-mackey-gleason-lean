import EffectiveMackeyGleason.PeelingBands
import EffectiveMackeyGleason.ConvexRowsFit
import EffectiveMackeyGleason.FiveAxesGrid

/-! Realization of the middle-band position and even costs using
rectangle recovery and the single-layer change of axes. -/
noncomputable section
namespace EMG.Peeling
open SharpCapacity

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Spectrum X} {A : Spectrum Y} {μ : X → ℝ} {B ε : ℝ} {n : ℕ}

structure Action (S : Spectrum X) (T : X → X) : Prop where
  zero : T 0 = 0
  proj : ∀ x, S.proj x → S.proj (T x)
  orth : ∀ x y, S.proj x → S.proj y → S.orth x y → S.orth (T x) (T y)
  sum : ∀ x y, S.proj x → S.proj y → S.orth x y → T (x + y) = T x + T y
  twice : ∀ x, S.proj x → T (T x) = x

theorem odd_data {T : X → X} (d : Data S μ B ε) (t : Action S T) :
    Data S (odd μ T) B ε := by
  refine ⟨d.bound_nonneg,d.error_nonneg,by simp [odd,t.zero],?_,?_⟩
  · intro x hx
    have l := abs_le.mp (d.bound x hx)
    have r := abs_le.mp (d.bound _ (t.proj x hx))
    unfold odd
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro x y hx hy h
    have l := d.add x y hx hy h
    have r := d.add _ _ (t.proj _ hx) (t.proj _ hy) (t.orth x y hx hy h)
    unfold defect at l r ⊢
    unfold odd
    rw [t.sum x y hx hy h]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp l).1,(abs_le.mp r).2],
      by linarith only [(abs_le.mp l).2,(abs_le.mp r).1]⟩

theorem middle_position (graphs : Expanders) (transport : Transport Z)
    (r : ConvexRows.Retract Y Z) (d : Data S μ B ε) (R : Signs X n) (j : ℕ)
    (t : Action S R.T) (f : Action S (R.F j))
    (C : ConvexRows.Chart S Y) (flip : C.flip = R.F j)
    (null : ∀ x, S.proj x → C.null x → R.F j x = x ∨
      (R.T x = x ∧ R.T (R.F j x) = R.F j x))
    (entry : X →L[ℝ] Y)
    (stable : ∀ k < j, ∀ x, R.valid x → entry (R.F k x) = entry x)
    (recov : ∀ x, R.valid x → ConvexRows.Recovery C x (entry x)) :
    Position R μ j Final.rectangle ε := by
  have v : ConvexRows.Values C (pair μ R.T (R.F j)) B ε := by
    refine ⟨odd_data (odd_data d t) f,?_,?_⟩
    · intro x hx z
      rcases null x hx z with a | ⟨a,b⟩
      · simp [pair,a]
      · simp [pair,odd,a,b]
    · intro x hx
      rw [flip,pair,pair,f.twice _ hx]
      ring
  obtain ⟨L,hL⟩ := ConvexRows.rectangle graphs transport r v
  rw [Final.row_costs.2.1]
  refine ⟨L.comp entry,?_,fun x hx => hL _ _ (recov x hx)⟩
  intro k hk x hx
  simp only [ContinuousLinearMap.comp_apply,stable k hk x hx]

namespace Grid
variable {U : X → Prop} {V : Y → Prop}

def push (G : Grid V) (L : Y →L[ℝ] X) (h : ∀ i, U (L (G.y i))) : Grid U where
  count := G.count
  w := G.w
  y i := L (G.y i)
  pos := G.pos
  total := G.total
  mem := h

theorem push_mean (G : Grid V) (L : Y →L[ℝ] X) (h : ∀ i, U (L (G.y i))) :
    (G.push L h).mean = L G.mean := by simp [push,mean,map_sum]

end Grid

theorem diagonal_fit (d : Data S μ B ε)
    (a : FiveAxes.Diagonal S A) (U : X → Prop) (cut : X →L[ℝ] Y)
    (h : ∀ x, U x → A.proj (cut x) ∧ a.embed (cut x) = x) :
    Fits μ U (29 * ε) := by
  obtain ⟨L,t⟩ := TightCharge.fit a.refine a.sums (FiveAxes.restrict d a)
  refine ⟨L.comp cut,fun x hx => ?_⟩
  have k := t _ (h x hx).1
  rw [Function.comp_apply,(h x hx).2] at k
  exact k

theorem middle_even (d : Data S μ B ε)
    (a : FiveAxes.Diagonal S A) {p q : X} {r : FiveAxes.Orbit X} {f : ℕ → Y}
    (hf : ∀ j, A.proj (f j))
    (layer : FiveAxes.Layers S 1 r (fun j => a.embed (f j)))
    (ref : FiveAxes.Reflections r p q) {x : Y}
    (bits : HasSum (fun j => EMG.weight j • f j) x)
    (G : Grid A.proj) {δ : ℝ} (dist : ‖x - G.mean‖ ≤ δ)
    {U : X → Prop} (mem : ∀ i, U (a.embed (G.y i))) :
    ‖(G.push a.embed mem).mean - a.embed x‖ ≤ ‖a.embed‖ * δ ∧
    |(μ p + μ q) / 2 - (G.push a.embed mem).value μ| ≤
      (Final.regroup + 2) * ε + (2 * B + 72 * ε) * δ := by
  constructor
  · rw [Grid.push_mean,← map_sub]
    refine (a.embed.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rwa [norm_sub_rev]
  · have t := FiveAxes.mesh d a hf layer ref bits G dist
    change |(μ p + μ q) / 2 - G.value (μ ∘ a.embed)| ≤ _
    rw [Final.row_costs.2.2.1]
    norm_num at t
    linarith only [t,d.error_nonneg]

end EMG.Peeling
