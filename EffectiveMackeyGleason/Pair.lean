import EffectiveMackeyGleason.Spectral
import EffectiveMackeyGleason.Constants

noncomputable section
namespace EMG
open Constants
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A nonempty ordered orthogonal decomposition, padded by zero if necessary. -/
inductive Cut (S : Spectrum X) : List X → Prop
  | single {p} : S.proj p → Cut S [p]
  | cons {p l} : S.proj p → Cut S l → S.orth p l.sum → Cut S (p::l)

variable {S : Spectrum X} {μ : X → ℝ} {B ε G : ℝ}

theorem reassemble (h : Data S μ B ε) {l : List X} (a : Cut S l) :
    S.proj l.sum ∧ |μ l.sum - (l.map μ).sum| ≤ (l.length - 1 : ℝ)*ε := by
  induction a with
  | single hp => simp [hp]
  | @cons p l hp _ ho ih =>
    refine ⟨by simpa using S.sum_proj hp ih.1 ho, ?_⟩
    have t := abs_le.mp (h.add p l.sum hp ih.1 ho)
    unfold defect at t
    have u := abs_le.mp ih.2
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Inputs to the fixed-net argument: an attained minimum on the block
and a finite coordinate approximation for the residual at that minimum. -/
def NearOn (P : W → Prop) (f : W → ℝ) (φ : W →L[ℝ] ℝ) (v : ℝ) :=
  ∀ p, P p → |f p - φ p| ≤ v

structure NetInput (P : W → Prop) (f : W → ℝ) (G ε : ℝ) where
  best : W →L[ℝ] ℝ
  radius : ℝ
  hit : NearOn P f best radius
  minimal : ∀ ψ r, NearOn P f ψ r → radius ≤ r
  size : ℝ
  mesh : size ≤ 3*(1+8*Real.sqrt 2)^4 / fixedNet^4
  correction : W →L[ℝ] ℝ
  estimate : NearOn P (fun p => f p - best p) correction
    (2 * E₁ G radius ε fixedNet size + (7+6*K)*ε)

theorem net_fit {P : W → Prop} {f : W → ℝ} (w : NetInput P f G ε)
    (hg : 0 ≤ G) (he : 0 ≤ ε) : NearOn P f w.best (boot G * ε) := by
  have H := fixedNet_boot (d := w.radius) hg he w.mesh (w.minimal (w.best + w.correction) _ (by
    intro p hp
    simpa only [ContinuousLinearMap.add_apply, ← sub_sub] using w.estimate p hp))
  exact fun p hp => (w.hit p hp).trans H

/-- The domain W is the real self-adjoint part of the algebra of one pair.
The first four cuts are the common atoms, the last two are the generic blocks. -/
structure PairInput (S : Spectrum X) (A : Spectrum W) (μ : X → ℝ) (G ε : ℝ) where
  embed : W →ₗ[ℝ] X
  projected : ∀ p, A.proj p → S.proj (embed p)
  orthogonal : ∀ p q, A.proj p → A.proj q → A.orth p q → S.orth (embed p) (embed q)
  atoms : Fin 4 → W → X
  atomValue : Fin 4 → W →L[ℝ] ℝ
  atomic : ∀ i p, A.proj p → μ (atoms i p) = atomValue i p
  first : W →L[ℝ] X
  second : W →L[ℝ] X
  leftProj : X → Prop
  rightProj : X → Prop
  leftMem : ∀ p, A.proj p → leftProj (first p)
  rightMem : ∀ p, A.proj p → rightProj (second p)
  leftNet : NetInput leftProj μ G ε
  rightNet : NetInput rightProj μ G ε
  pieces : ∀ p, A.proj p →
    let l := [atoms 0 p, atoms 1 p, atoms 2 p, atoms 3 p, first p, second p]
    Cut S l ∧ l.sum = embed p

variable {A : Spectrum W}

theorem pull_data (d : Data S μ B ε) (w : PairInput S A μ G ε) :
    Data A (μ ∘ w.embed) B ε := by
  refine ⟨d.bound_nonneg, d.error_nonneg, by simp [d.zero],
    fun p hp => d.bound _ (w.projected p hp), ?_⟩
  intro p q hp hq ho
  simpa [defect] using d.add _ _ (w.projected p hp) (w.projected q hq) (w.orthogonal p q hp hq ho)

theorem single_pair (d : Data S μ B ε) (hg : 0 ≤ G) (w : PairInput S A μ G ε) :
    ∃ φ, Fits A (μ ∘ w.embed) φ (D G * ε) ∧ ‖φ‖ ≤ 2 * (B + D G * ε) := by
  let φ := w.atomValue 0 + w.atomValue 1 + w.atomValue 2 + w.atomValue 3 +
    w.leftNet.best.comp w.first + w.rightNet.best.comp w.second
  have fit : Fits A (μ ∘ w.embed) φ (D G * ε) := by
    intro p hp
    obtain ⟨a,b⟩ := w.pieces p hp
    have h := reassemble d a
    rw [b] at h
    have H := abs_le.mp h.2
    have L := abs_le.mp (net_fit w.leftNet hg d.error_nonneg _ (w.leftMem p hp))
    have R := abs_le.mp (net_fit w.rightNet hg d.error_nonneg _ (w.rightMem p hp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero, w.atomic _ _ hp] at H
    simp only [φ, D, Function.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at L R ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨φ,fit,fit_norm (pull_data d w) (mul_nonneg (D_pos hg).le d.error_nonneg) fit⟩

theorem pair_modulus (d : Data S μ B ε) (hg : 0 ≤ G) (w : PairInput S A μ G ε)
    {p q : W} (hp : A.proj p) (hq : A.proj q) :
    |μ (w.embed p) - μ (w.embed q)| ≤ 2*(B + D G*ε)*‖p-q‖ + 2*D G*ε := by
  obtain ⟨φ,hf,hn⟩ := single_pair d hg w
  have H := (φ.le_opNorm (p-q)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [Real.norm_eq_abs, map_sub] at H
  have L := abs_le.mp (hf p hp)
  have R := abs_le.mp (hf q hq)
  simp only [Function.comp_apply] at L R
  have M := abs_le.mp H
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end EMG
