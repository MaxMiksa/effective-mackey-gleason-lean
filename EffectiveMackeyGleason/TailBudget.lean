import EffectiveMackeyGleason.TailBands

noncomputable section
namespace EMG.Tail.Band
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}
  {A D F : Set (Band S Y)}

/-- A nonempty test collection may include a zero rectangle. All prices
are measured in absolute units before dividing by the noise bound. -/
def demands (g : X → ℝ) (A : Set (Band S Y)) : Set ℝ :=
  {r | ∃ a ∈ A, a.Lower g r}

def budget (g : X → ℝ) (A : Set (Band S Y)) := sSup (demands g A)

def InhabitedTests (A : Set (Band S Y)) := ∃ a ∈ A, ∃ p, a.test p

theorem budget_le (h : InhabitedTests A) {k : ℝ}
    (u : ∀ a ∈ A, ∀ r, Lower a g r → r ≤ k) : budget g A ≤ k := by
  obtain ⟨a,ha,p,hp⟩ := h
  have l : Lower a g 0 := fun L t v => (abs_nonneg _).trans (v p hp)
  refine csSup_le (s:=demands g A) ⟨0,a,ha,l⟩ ?_
  rintro r ⟨b,hb,v⟩
  exact u b hb r v

theorem single_budget (h : InhabitedTests A)
    (fit : ∀ a ∈ A, Upper a g (147*ε)) : budget g A ≤ 147*ε := by
  apply budget_le h
  intro a ha r hr
  obtain ⟨L,w⟩ := fit a ha
  exact hr L _ w

theorem pair_budget (d : Data S g B ε) (ha : InhabitedTests A) (hf : InhabitedTests F)
    (fit : ∀ a ∈ A, ∀ f ∈ F, ∃ c, Join a f c ∧ Upper c g (147*ε)) :
    budget g A + budget g F ≤ 148*ε := by
  apply (le_sub_iff_add_le).mp
  apply budget_le ha
  intro a ia r hr
  apply (le_sub_comm).mp
  apply budget_le hf
  intro f jf s hs
  obtain ⟨c,j,k⟩ := fit a ia f jf
  linarith only [two_bands d j hr hs k]

theorem triple_budget (d : Data S g B ε) (ha : InhabitedTests A)
    (hd : InhabitedTests D) (hf : InhabitedTests F)
    (fit : ∀ a ∈ A, ∀ b ∈ D, ∀ f ∈ F, ∃ u v, Join a b u ∧ Join u f v ∧ Upper v g (147*ε)) :
    budget g A + budget g D + budget g F ≤ 149*ε := by
  apply le_sub_iff_add_le.mp
  apply le_sub_iff_add_le.mp
  apply budget_le ha
  intro a ia r hr
  apply le_sub_comm.mp
  apply budget_le hd
  intro b ib s hs
  rw [sub_sub,add_comm (budget g F),← sub_sub,le_sub_comm]
  apply budget_le hf
  intro f jf t ht
  obtain ⟨u,v,j,k,w⟩ := fit a ia b ib f jf
  linarith only [three_bands d j k hr hs ht w]

end EMG.Tail.Band
