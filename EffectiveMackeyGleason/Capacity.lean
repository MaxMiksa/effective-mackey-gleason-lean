import EffectiveMackeyGleason.Separation
import EffectiveMackeyGleason.MackeyGleason

noncomputable section
namespace EMG.Capacity
open Potentials Flow Finset Filter Constants
open scoped Topology
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n m : ℕ}

def gap : ℝ := 32 * (1 - Real.sqrt 31 / 16)

def tail (s : Dart n ≃ Fin m × Bool) (e : Fin m) := (s.symm (e,true)).1
def head (s : Dart n ≃ Fin m × Bool) (e : Fin m) := (s.symm (e,false)).1

omit [NormedSpace ℝ X] in
theorem incidence (s : Dart n ≃ Fin m × Bool) (j : Fin m → X) (v : Fin n) :
    ∑ i, signed s j (v,i) = divergence (tail s) (head s) j v := by
  let f := fun a : Dart n => if a.1 = v then signed s j a else 0
  have h := Equiv.sum_comp s.symm f
  have right : ∑ a, f a = ∑ i, signed s j (v,i) := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single v]
    · simp [f]
    · intro i hi
      simp [f,hi]
  rw [← right,← h,Fintype.sum_prod_type,divergence,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [Fintype.sum_bool,f,signed,tail,head,sub_eq_add_neg]
  split <;> simp

def Expanders : Prop :=
  ∀ N : ℕ, ∃ n m : ℕ, N < n ∧ ∃ s : Dart n ≃ Fin m × Bool, Gap (tail s) (head s) gap

/-- Only a finite tuple in the full real dual is transported at once. -/
structure Approximation (ξ : Fin n → X →L[ℝ] ℝ) where
  Y : ℕ → Type u
  B : ℕ → Type u
  H : ℕ → Type u
  [groupY : ∀ i, NormedAddCommGroup (Y i)]
  [groupB : ∀ i, NormedAddCommGroup (B i)]
  [spaceB : ∀ i, NormedSpace ℝ (B i)]
  [groupH : ∀ i, NormedAddCommGroup (H i)]
  [spaceH : ∀ i, InnerProductSpace ℝ (H i)]
  restrict : ∀ i, (X →L[ℝ] ℝ) → Y i
  extend : ∀ i, Y i → (X →L[ℝ] ℝ)
  down : ∀ j x y, ‖restrict j x - restrict j y‖ ≤ ‖x - y‖
  up : ∀ j x y, ‖extend j x - extend j y‖ ≤ ‖x - y‖
  conv : ∀ i, Tendsto (fun j => extend j (restrict j (ξ i))) atTop (𝓝 (ξ i))
  embed : ∀ i, B i → Y i
  iso : ∀ i, Isometry (embed i)
  dense : ∀ i, DenseRange (embed i)
  J : ∀ i, B i →ₗ[ℝ] H i
  S : ∀ i, B i → B i
  P : ∀ i, B i → ℝ
  calcData : ∀ i, Calculus (J i) (S i) (P i)

def Transport (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ {n : ℕ} (ξ : Fin n → X →L[ℝ] ℝ), Nonempty (Approximation ξ)

theorem poincare [Nonempty (Fin n)] (s : Dart n ≃ Fin m × Bool)
    (g : Gap (tail s) (head s) gap) (t : Transport X) (ξ : Fin n → X →L[ℝ] ℝ) :
    radius ξ ≤ capacity * variation (tail s) (head s) ξ := by
  obtain ⟨a⟩ := t ξ
  letI := a.groupY
  letI := a.groupB
  letI := a.spaceB
  letI := a.groupH
  letI := a.spaceH
  exact finite_corners g (mul_pos (by norm_num) kappa_den_pos) ξ
    a.restrict a.extend a.down a.up a.conv a.embed a.iso a.dense a.J a.S a.P a.calcData

theorem family (g : Expanders) (t : Transport X) : Family X capacity := by
  intro δ hδ N
  obtain ⟨n,m,hn,s,hg⟩ := g N
  haveI : Nonempty (Fin n) := ⟨⟨N,hn⟩⟩
  refine ⟨n,hn,incidenceGraph s,supports_of_edges s ?_⟩
  intro x hz hx
  have gp : 0 < gap := mul_pos (by norm_num) kappa_den_pos
  have cp : 0 ≤ capacity := div_nonneg (by norm_num) gp.le
  obtain ⟨j,hj,eq⟩ := Separation.flow_eta hg gp cp x hz hx (poincare s hg t) δ hδ
  exact ⟨j,fun v => (incidence s j v).trans (congrFun eq v),hj⟩

theorem linearization (g : Expanders) (t : Transport X) : Kzero X kappa :=
  linear_constant_of_family (family g t)

open Operator
variable {M : Type u} [CStarAlgebra M] {P : Type u} [CompleteLattice P] [HasCompl P]
  [Corners.Geometry P] {w : Model M} {f : Proj M → ℝ} {B ε : ℝ}

theorem unrestricted (no : NoCentralTwo M) (d : Datum f B ε)
    (input : Reduction w P (readout f) B ε G₁) (g : Expanders) (t : Transport (sa M)) :
    Estimate f B ε (effective G₁) :=
  unrestricted_of_reduction no d input (family g t)

theorem local_borel (no : NoCentralTwo M) (d : Datum f B ε) (reg : LocalBorel (readout f))
    (input : LocalBorel (readout f) → Reduction w P (readout f) B ε G₀)
    (g : Expanders) (t : Transport (sa M)) : Estimate f B ε (effective G₀) :=
  local_borel_of_reduction no d reg input (family g t)

end EMG.Capacity
