import EffectiveMackeyGleason.RealizeBest

noncomputable section
namespace EMG.Realize
open CornerPrice
open scoped Matrix.L2OpNorm

variable {n : ℕ} {μ : Space n → ℝ} {ε E A B : ℝ}

def flipAt (p : Point n) : Space n →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (1-(p.val+p.val))*x*(1-(p.val+p.val))
      map_add' := by intros; rw [mul_add,add_mul]
      map_smul' := by intros; rw [mul_smul_comm,smul_mul_assoc]; rfl }

def shift (μ : Space n → ℝ) (ψ : Space n →L[ℝ] ℝ) := fun x => μ x - ψ x

theorem shift_add (add : Additive μ ε) (ψ : Space n →L[ℝ] ℝ) :
    Additive (shift μ ψ) ε := by
  intro p q h
  unfold shift
  rw [map_add]
  convert add p q h using 2
  ring

def adjust (L ψ : Space n →L[ℝ] ℝ) (J : Space n →L[ℝ] Space n) :=
  L - (1/2:ℝ) • (ψ - ψ.comp J)

theorem shift_odd (L ψ : Space n →L[ℝ] ℝ) (J : Space n →L[ℝ] Space n)
    (x : Space n) (h : |(μ x - μ (J x))/2 - L x| ≤ E*ε) :
    |(shift μ ψ x - shift μ ψ (J x))/2 - adjust L ψ J x| ≤ E*ε := by
  simp only [shift,adjust,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul]
  convert h using 2
  ring

/-- The diagonal splitting and reflection in a cut are tied to the actual matrices. -/
structure PhysicalCut (p q r : Point n) (μ : Space n → ℝ) (ε E A : ℝ) extends
    CornerPrice.Cut (Inside p) (Inside q) (Inside r) μ ε E A where
  recover : ∀ x, diag x → parts.l x + parts.r x = x
  action : ∀ x, Inside r x → reflect x = flipAt p x
  midpoint : ∀ x, Inside r x → D x = (1/2:ℝ) • (x + flipAt p x)

def shift_cut {p q r : Point n} (C : PhysicalCut p q r μ ε E A)
    (ψ : Space n →L[ℝ] ℝ) :
    CornerPrice.Cut (Inside p) (Inside q) (Inside r) (shift μ ψ) ε E A := by
  refine ⟨C.diag,C.zero,⟨C.parts.l,C.parts.r,C.parts.left,C.parts.right,?_⟩,
    C.D,adjust C.L ψ (flipAt p),flipAt p,?_,?_⟩
  · intro x hx
    have e := congrArg ψ (C.recover x hx)
    rw [map_add] at e
    unfold shift
    convert C.parts.merge x hx using 2
    linarith
  · intro x hx
    apply shift_odd
    rw [← C.action x hx]
    exact C.odd x hx
  intro x hx δ hd
  let t := δ / (‖ψ‖+1)
  have ht : 0 < t := by unfold t; positivity
  have eq : t*(‖ψ‖+1) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨G,m,v⟩ := C.even x hx t ht
  have bound := (ψ.le_opNorm (G.mean-C.D x)).trans
    (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  rw [Real.norm_eq_abs,map_sub,C.midpoint x hx,map_smul,map_add,smul_eq_mul] at bound
  rw [C.action x hx] at v
  have a : G.value (shift μ ψ) = G.value μ - ψ G.mean := by
    simp only [Peeling.Grid.value,shift,Peeling.Grid.mean,map_sum,map_smul,smul_eq_mul,
      mul_sub,Finset.sum_sub_distrib]
  refine ⟨G,m.trans (by nlinarith [norm_nonneg ψ]),?_⟩
  rw [a]
  unfold shift
  exact abs_le.mpr ⟨by linarith only [eq,(abs_le.mp bound).1,(abs_le.mp v).1],
    by linarith only [eq,(abs_le.mp bound).2,(abs_le.mp v).2]⟩

def Exchange (μ : Space n → ℝ) (ε E : ℝ) :=
  ∀ p q : Point n, q.val.rank = p.val.rank → Commute p.val q.val →
    ∃ (J : Space n →L[ℝ] Space n) (L : Space n →L[ℝ] ℝ),
      (∀ x, Inside q x → Inside p (J x)) ∧
      ∀ x, Inside q x → |(μ x - μ (J x))/2 - L x| ≤ E*ε

theorem centered_fits (bd : ∀ p : Point n, |μ p.val| ≤ B) (add : Additive μ ε)
    (cuts : ∀ p q r : Point n, Split p q r → PhysicalCut p q r μ ε E A)
    (ex : Exchange μ ε E) :
    ∃ ψ : Space n →L[ℝ] ℝ, Nonempty (LocalFits (shift μ ψ) ε E A) := by
  obtain ⟨ψ,d,best,c⟩ := center_exists bd
  refine ⟨ψ,⟨⟨d,fun p => (best p).some,c,shift_add add ψ,
    fun p q r s => shift_cut (cuts p q r s) ψ,?_⟩⟩⟩
  intro p q h k
  obtain ⟨J,L,m,t⟩ := ex p q h k
  exact ⟨J,adjust L ψ J,m,fun x hx => shift_odd L ψ J x (t x hx)⟩

end EMG.Realize
