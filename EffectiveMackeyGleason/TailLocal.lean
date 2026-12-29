import EffectiveMackeyGleason.TailEven
import EffectiveMackeyGleason.TailOdd
import EffectiveMackeyGleason.Peeling
import EffectiveMackeyGleason.OddFit

noncomputable section
namespace EMG.Tail
open FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε b R ρ : ℝ} {m : ℕ}

/-- Row maps and spectral cuts are shared by all tests in a table. -/
structure Rows (S : Spectrum X) (g : X → ℝ) (b ε : ℝ) where
  valid : X → Prop
  T : X → X
  F : ℕ → X → X
  U : ℕ → X → X
  V : ℕ → X → X
  term : ℕ → X →L[ℝ] ℝ
  preserve : ∀ k < 3, ∀ x, valid x → valid (F k x)
  reflect : ∀ x, valid x → Peeling.walk F x 3 = T x
  twice : ∀ x, valid x → T (T x) = x
  stable : ∀ j < 3, ∀ k < j, ∀ x, valid x → term j (F k x) = term j x
  orient : ∀ j < 3, ∀ x, valid x →
    (T = U j ∧ F j = V j) ∨ Reversal S T (F j) (U j) (V j) x
  fit : ∀ j < 3, ∀ x, valid x → |both g (U j) (V j) x-term j x| ≤ b*ε

def Rows.row (r : Rows S g b ε) (d : Data S g B ε) : Peeling.Row g 3 (b+1) ε where
  valid := r.valid
  T := r.T
  F := r.F
  term := r.term
  preserve := r.preserve
  reflect := r.reflect
  twice := r.twice
  stable := r.stable
  localFit := by
    intro j hj x hx
    change |both g r.T (r.F j) x-r.term j x| ≤ _
    have t := r.fit j hj x hx
    rcases r.orient j hj x hx with ⟨i,k⟩ | u
    · rw [i,k]
      linarith [d.error_nonneg]
    · have v := abs_le.mp (reversal d u)
      rw [abs_le] at t ⊢
      constructor <;> linarith only [t,v]

def price (b : ℝ) := 3*b+3+282

theorem local_cost (d : Data S g B ε) (r : Rows S g b ε)
    {p : X} (hp : r.valid p) (hm : 0 < m) {a : Orbit X} {n : ℕ} (hn : n ≤ 3)
    {f : Fin m → X} (hr : 0 ≤ R) (ref : Reflections a p (r.T p))
    (h : Union S g ε R m n a f) :
    |g p-avg (g ∘ f)-(r.row d).linear p| ≤ price b*ε+3*R := by
  have i := abs_le.mp ((r.row d).estimate (x:=p) hp)
  change -(↑(3:ℕ)*(b+1)*ε) ≤ (g p-g (r.T p))/2-(r.row d).linear p ∧
    (g p-g (r.T p))/2-(r.row d).linear p ≤ ↑(3:ℕ)*(b+1)*ε at i
  push_cast at i
  have j := abs_le.mp (even282 d hm hn hr ref h)
  unfold price
  rw [abs_le]
  constructor <;> linarith only [i,j]

/-- The error accounts for the linear map on the incoming relation,
not its supremum over all projections. -/
theorem table_step {ι : Type*} [Fintype ι] (d : Data S g B ε)
    (r : Rows S g b ε) (hb : 0 ≤ b) (hr : 0 ≤ R) (hm : 0 < m)
    (D : X →L[ℝ] X) (contract : ‖D‖ ≤ 1)
    (c : ι → ℝ) (p : ι → X) (f : ι → Fin m → X)
    (mass : ∑ i, |c i| ≤ 1) (small : ‖∑ i, c i • p i‖ ≤ ρ)
    (valid : ∀ i, r.valid (p i)) (mesh : ∀ i, ‖D (p i)-avg (f i)‖ ≤ 1/m)
    (blocks : ∀ i, ∃ a n, n ≤ 3 ∧ Reflections a (p i) (r.T (p i)) ∧
      Union S g ε R m n a (f i)) :
    (∑ ij : ι × Fin m, |OddFit.splitWeight c ij| ≤ 1) ∧
    ‖∑ ij : ι × Fin m, OddFit.splitWeight c ij • f ij.1 ij.2‖ ≤ ρ+1/m ∧
    |(∑ i, c i*g (p i))-∑ ij : ι × Fin m, OddFit.splitWeight c ij*g (f ij.1 ij.2)| ≤
      price b*ε+3*R+‖(r.row d).linear‖*ρ := by
  refine ⟨(OddFit.total_weight hm c).trans_le mass,?_⟩
  have he := d.error_nonneg
  apply OddFit.threshold_replacement g D (r.row d).linear mass
    (by unfold price; positivity) small contract mesh
  intro i
  obtain ⟨a,n,hn,u,v⟩ := blocks i
  exact local_cost d r (valid i) hm hn hr u v

theorem seven_local (z : ℕ → ℝ) (err : ℕ → ℝ)
    (h : ∀ i < 7, |z i-z (i+1)| ≤ price b*ε+err i) :
    |z 0-z 7| ≤ 7*(3*b+3+282)*ε+∑ i ∈ Finset.range 7, err i := by
  have t := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.range 7) (fun i hi => h i (Finset.mem_range.mp hi)))
  rw [Finset.sum_range_sub',Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at t
  push_cast at t
  simpa only [price,mul_assoc] using t

theorem seven_147 (z : ℕ → ℝ) (err : ℕ → ℝ)
    (h : ∀ i < 7, |z i-z (i+1)| ≤ price 147*ε+err i) :
    |z 0-z 7| ≤ 5082*ε+∑ i ∈ Finset.range 7, err i := by
  have t := seven_local z err h
  norm_num at t
  exact t

end EMG.Tail
