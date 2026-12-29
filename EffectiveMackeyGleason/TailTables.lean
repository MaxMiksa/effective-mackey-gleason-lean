import EffectiveMackeyGleason.TailLocal

noncomputable section
namespace EMG.Tail
open FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε b R K ρ : ℝ} {m : ℕ}

/-- The index type may grow after each threshold replacement. -/
structure Table (X : Type*) where
  index : Type
  [finite : Fintype index]
  c : index → ℝ
  p : index → X
  mass : ∑ i, |c i| ≤ 1

attribute [instance] Table.finite

def Table.value (w : Table X) (g : X → ℝ) := ∑ i, w.c i*g (w.p i)
def Table.size (w : Table X) := ‖∑ i, w.c i • w.p i‖

structure Round (d : Data S g B ε) (b R K : ℝ) (m : ℕ) (w : Table X) where
  rows : Rows S g b ε
  bound : ‖(rows.row d).linear‖ ≤ K
  D : X →L[ℝ] X
  contract : ‖D‖ ≤ 1
  f : w.index → Fin m → X
  valid : ∀ i, rows.valid (w.p i)
  mesh : ∀ i, ‖D (w.p i)-avg (f i)‖ ≤ 1/m
  blocks : ∀ i, ∃ a n, n ≤ 3 ∧ Reflections a (w.p i) (rows.T (w.p i)) ∧
    Union S g ε R m n a (f i)

variable {d : Data S g B ε} {w : Table X}

def Round.next (h : Round d b R K m w) (hm : 0 < m) : Table X where
  index := w.index × Fin m
  c := OddFit.splitWeight w.c
  p := fun ij => h.f ij.1 ij.2
  mass := (OddFit.total_weight hm w.c).trans_le w.mass

theorem Round.estimate (h : Round d b R K m w) (hm : 0 < m)
    (hb : 0 ≤ b) (hr : 0 ≤ R) :
    (h.next hm).size ≤ w.size+1/m ∧
    |w.value g-(h.next hm).value g| ≤ price b*ε+3*R+K*w.size := by
  obtain ⟨_,a,c⟩ := table_step d h.rows hb hr hm h.D h.contract w.c w.p h.f
    w.mass (le_refl w.size) h.valid h.mesh h.blocks
  exact ⟨a,c.trans (add_le_add_left (mul_le_mul_of_nonneg_right h.bound (show 0 ≤ w.size from norm_nonneg _)) _)⟩

theorem seven_tables (d : Data S g B ε) (hm : 0 < m) (hb : 0 ≤ b) (hr : 0 ≤ R)
    (hk : 0 ≤ K) (t : ℕ → Table X) (init : (t 0).size ≤ ρ)
    (run : ∀ i < 7, ∃ h : Round d b R K m (t i), h.next hm = t (i+1)) :
    (t 7).size ≤ ρ+7/m ∧
    |(t 0).value g-(t 7).value g| ≤
      7*(3*b+3+282)*ε+21*R+K*(7*ρ+21/m) := by
  have aux (i) (hi : i < 7) :
      (t (i+1)).size ≤ (t i).size+1/m ∧
      |(t i).value g-(t (i+1)).value g| ≤ price b*ε+3*R+K*(t i).size := by
    obtain ⟨h,e⟩ := run i hi
    rw [← e]
    exact h.estimate hm hb hr
  have size (i : ℕ) (hi : i ≤ 7) : (t i).size ≤ ρ+i/m := by
    induction i with
    | zero => simpa using init
    | succ i ih =>
      refine (aux i hi).1.trans ?_
      push_cast
      rw [add_div,← add_assoc]
      exact add_le_add_right (ih (by omega)) _
  have cost (i : ℕ) (hi : i < 7) :
      |(t i).value g-(t (i+1)).value g| ≤ price b*ε+(3*R+K*(ρ+i/m)) := by
    rw [← add_assoc]
    exact (aux i hi).2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (size i hi.le) hk) _)
  have a := seven_local (fun i => (t i).value g) (fun i => 3*R+K*(ρ+i/m)) cost
  refine ⟨by simpa using size 7 le_rfl,a.trans_eq ?_⟩
  norm_num [Finset.sum_range_succ]
  ring

end EMG.Tail
