import EffectiveMackeyGleason.RealizePrice

noncomputable section
namespace EMG.Realize
open CornerPrice
open scoped Matrix.L2OpNorm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def differences (S : X → Prop) :
    (X →L[ℝ] ℝ) →ₗ[ℝ] ({x // S x} × {x // S x} → ℝ) where
  toFun φ i := φ i.1.val - φ i.2.val
  map_add' := by intros; funext i; simp; ring
  map_smul' := by intros; funext i; simp [mul_sub]

/-- Compactness in the space of evaluation differences suffices, even when
the projections do not span the ambient space. -/
theorem best_exists {S : X → Prop} {μ : X → ℝ} {B : ℝ}
    (zero : S 0) (bd : ∀ x, S x → |μ x| ≤ B) :
    ∃ d, Nonempty (Best S μ d) := by
  let I := {x // S x} × {x // S x}
  let f : I → ℝ := fun i => μ i.1.val - μ i.2.val
  have cap (i : I) : |f i| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (bd _ i.1.property) (bd _ i.2.property))
  let K : Set (ℝ × (I → ℝ)) :=
    (Set.Icc 0 B ×ˢ {g | ∀ i, g i ∈ Set.Icc (-(4*B)) (4*B)}) ∩
      ({z | z.2 ∈ LinearMap.range (differences S)} ∩
        {z | ∀ i, |f i - z.2 i| ≤ 2*z.1})
  have compact : IsCompact K := by
    apply (isCompact_Icc.prod (isCompact_pi_infinite (fun _ => isCompact_Icc))).inter_right
    apply IsClosed.inter
    · exact (LinearMap.range (differences S)).closed_of_finiteDimensional.preimage continuous_snd
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_const.sub ((continuous_apply i).comp continuous_snd)).abs
      (continuous_const.mul continuous_fst)
  have mem (φ : X →L[ℝ] ℝ) (t : ℝ) (h : Spread S μ φ t) (ht : t ≤ B) :
      (t,differences S φ) ∈ K := by
    have e (i : I) : |f i - differences S φ i| ≤ 2*t := by
      change |μ i.1.val - μ i.2.val - (φ i.1.val - φ i.2.val)| ≤ _
      exact abs_le.mpr ⟨by linarith only [h _ i.2.property _ i.1.property],
        by linarith only [h _ i.1.property _ i.2.property]⟩
    refine ⟨⟨⟨by linarith [h 0 zero 0 zero],ht⟩,?_⟩,⟨φ,rfl⟩,e⟩
    intro i
    exact ⟨by linarith only [ht,(abs_le.mp (e i)).2,(abs_le.mp (cap i)).1],
      by linarith only [ht,(abs_le.mp (e i)).1,(abs_le.mp (cap i)).2]⟩
  have trivialFit : Spread S μ 0 B := by
    intro x hx y hy
    simp only [ContinuousLinearMap.zero_apply,sub_zero]
    exact (le_abs_self _).trans (cap (⟨x,hx⟩,⟨y,hy⟩))
  obtain ⟨⟨d,g⟩,hd,hmin⟩ := compact.exists_isMinOn
    ⟨_,mem 0 B trivialFit le_rfl⟩ continuous_fst.continuousOn
  obtain ⟨φ,hφ⟩ := hd.2.1
  change differences S φ = g at hφ
  subst g
  refine ⟨d,⟨⟨φ,?_,?_⟩⟩⟩
  · intro x hx y hy
    have a := (abs_le.mp (hd.2.2 (⟨x,hx⟩,⟨y,hy⟩))).2
    change μ x - μ y - (φ x - φ y) ≤ 2*d at a
    linarith
  intro ψ t h
  rcases le_total t B with a|a
  · exact hmin (mem ψ t h a)
  · exact hd.1.1.2.trans a

variable {n : ℕ} {μ : Space n → ℝ} {B : ℝ}

theorem corner_best (bd : ∀ p : Point n, |μ p.val| ≤ B) (p : Point n) :
    ∃ d, Nonempty (Best (Inside p) μ d) :=
  best_exists (inside_zero p) (fun x hx => bd ⟨x,hx.1,hx.2.1⟩)

theorem center_exists (bd : ∀ p : Point n, |μ p.val| ≤ B) :
    ∃ (ψ : Space n →L[ℝ] ℝ) (d : Point n → ℝ),
      (∀ p, Nonempty (Best (Inside p) (fun x => μ x - ψ x) (d p))) ∧
      Spread (Inside (full n)) (fun x => μ x - ψ x) 0 (d (full n)) := by
  choose d h using corner_best bd
  let L := (h (full n)).some.φ
  refine ⟨L,d,?_,(residual_best (h (full n)).some).hit⟩
  intro p
  let r := (h p).some
  refine ⟨⟨r.φ-L,?_,?_⟩⟩
  · intro x hx y hy
    simp only [ContinuousLinearMap.sub_apply]
    linarith only [r.hit x hx y hy]
  intro φ t ht
  apply r.least (L+φ)
  intro x hx y hy
  simp only [ContinuousLinearMap.add_apply]
  linarith only [ht x hx y hy]

end EMG.Realize
