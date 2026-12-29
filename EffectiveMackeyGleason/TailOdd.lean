import EffectiveMackeyGleason.TailRows

noncomputable section
namespace EMG.Tail
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {μ : X → ℝ} {B ε : ℝ}

/-- The projection calculus needed for one coordinate reflection. -/
structure Reflection (S : Spectrum X) where
  act : X →ₗ[ℝ] X
  involution : ∀ x, act (act x) = x
  proj : ∀ p, S.proj p → S.proj (act p)
  orth : ∀ p q, S.proj p → S.proj q → S.orth p q → S.orth (act p) (act q)

def odd (μ : X → ℝ) (T : X → X) (p : X) := (μ p-μ (T p))/2

theorem odd_data (d : Data S μ B ε) (T : Reflection S) :
    Data S (odd μ T.act) B ε := by
  refine ⟨d.bound_nonneg,d.error_nonneg,by simp [odd],?_,?_⟩
  · intro p hp
    have i := abs_le.mp (d.bound p hp)
    have j := abs_le.mp (d.bound _ (T.proj p hp))
    unfold odd
    rw [abs_le]
    constructor <;> linarith
  · intro p q hp hq o
    have i := abs_le.mp (d.add p q hp hq o)
    have j := abs_le.mp (d.add _ _ (T.proj p hp) (T.proj q hq) (T.orth p q hp hq o))
    unfold defect at i j ⊢
    simp only [odd,map_add,abs_le]
    constructor <;> linarith only [i,j]

def both (μ : X → ℝ) (T F : X → X) := odd (odd μ T) F

theorem values (d : Data S μ B ε) (T F : Reflection S) (C : Chart S Y)
    (comm : ∀ p, T.act (F.act p) = F.act (T.act p))
    (null : ∀ p, S.proj p → C.null p → T.act p = p ∨ F.act p = p)
    (flip : ∀ p, S.proj p → C.flip p = F.act p) :
    Values C (both μ T.act F.act) B ε := by
  refine ⟨odd_data (odd_data d T) F,?_,?_⟩
  · intro p hp z
    rcases null p hp z with e | e
    · simp [both,odd,comm,e]
    · simp [both,odd,e]
  · intro p hp
    rw [flip p hp]
    unfold both odd
    rw [F.involution]
    ring

/-- Reversing the orientation on just one central summand. -/
def Reversal (S : Spectrum X) (T F U V : X → X) (p : X) :=
  T (F p) = U (V p) ∧ ∃ a b c d,
    S.proj a ∧ S.proj b ∧ S.proj c ∧ S.proj d ∧
    S.orth a b ∧ S.orth c d ∧ S.orth a d ∧ S.orth c b ∧
    T p = a+b ∧ F p = c+d ∧ U p = a+d ∧ V p = c+b

theorem reversal (d : Data S μ B ε) {T F U V : X → X} {p : X}
    (h : Reversal S T F U V p) :
    |both μ T F p - both μ U V p| ≤ ε := by
  obtain ⟨e,a,b,c,r,ha,hb,hc,hr,o,s,t,u,i,j,k,l⟩ := h
  have x := abs_le.mp (d.add _ _ ha hb o)
  have y := abs_le.mp (d.add _ _ hc hr s)
  have z := abs_le.mp (d.add _ _ ha hr t)
  have w := abs_le.mp (d.add _ _ hc hb u)
  unfold defect at x y z w
  unfold both odd
  rw [e,i,j,k,l,abs_le]
  constructor <;> linarith only [x,y,z,w]

end EMG.Tail
