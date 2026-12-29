import EffectiveMackeyGleason.FiveAxes

noncomputable section
namespace EMG.Tail
open FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ} {a b t : Axes X}

/-- Mixing each of two rays with the same unused axis. -/
def Doubling (S : Spectrum X) (a b : Axes X) :=
  ∃ u v : Axes X, ∃ m : Orbit X, Change S a u ∧ Change S b v ∧
    Mix S v.1 m u.1 ∧ Mix S v.2 m u.2

theorem doubling (d : Data S g B ε) (h : Doubling S a b) :
    |2*diff g a - diff g b| ≤ 16*ε := by
  obtain ⟨u,v,m,i,j,k,l⟩ := h
  have r := abs_le.mp (change_axes d i)
  have s := abs_le.mp (change_axes d j)
  have y := abs_le.mp (mix d k)
  have z := abs_le.mp (mix d l)
  unfold diff at r s ⊢
  rw [abs_le]
  constructor <;> linarith only [r,s,y,z]

/-- The frame is reversed only on the upper spectral piece. -/
def Turn (S : Spectrum X) (a b t : Axes X) :=
  ∃ l u v, Split S l u a ∧ Split S l (v.2,v.1) b ∧ Complement S u v t

theorem turn (d : Data S g B ε) (h : Turn S a b t) :
    |diff g a - diff g b - diff g t| ≤ 8*ε := by
  obtain ⟨l,u,v,i,j,k⟩ := h
  have r := abs_le.mp (split_axes d i)
  have s := abs_le.mp (split_axes d j)
  have y := abs_le.mp (complement d k)
  simp only [diff] at r s y ⊢
  rw [abs_le]
  constructor <;> linarith only [r,s,y]

def Step (S : Spectrum X) (a b t : Axes X) :=
  ∃ u v, Turn S a u t ∧ Turn S b v t ∧ Doubling S u v

theorem step (d : Data S g B ε) (h : Step S a b t) :
    |2*diff g a - diff g t - diff g b| ≤ 40*ε := by
  obtain ⟨u,v,i,j,k⟩ := h
  have r := abs_le.mp (turn d i)
  have s := abs_le.mp (turn d j)
  have y := abs_le.mp (doubling d k)
  rw [abs_le]
  constructor <;> linarith only [r,s,y]

theorem fold_digit {t : ℝ} (h : 0 ≤ t) (u : t ≤ 1) :
    let d : ℝ := if 1/2 ≤ t then 1 else 0
    let ρ := fun s : ℝ => (1-d)*s+d*(1-s)
    0 ≤ ρ t ∧ ρ t ≤ 1/2 ∧ ρ (2*t-d) = 2*ρ t := by
  dsimp
  split <;> constructor <;> try constructor
  all_goals linarith

end EMG.Tail
