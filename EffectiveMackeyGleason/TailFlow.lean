import EffectiveMackeyGleason.TailTree
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace EMG.Tail
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}
  {C : Chart S Y} {x : Y}

theorem capacity :
    4 / (Real.sqrt 3 * (96-2*Real.sqrt 95)) < 1/32 := by
  have a : (1.73 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have b : Real.sqrt 95 < 10 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have c : 0 < 96-2*Real.sqrt 95 := by linarith
  rw [div_lt_iff₀ (mul_pos (by linarith : 0 < Real.sqrt 3) c)]
  linarith [mul_lt_mul_of_pos_right a c]

/-- A bounded divergence solution on arbitrarily large graphs. -/
def Flows (Y : Type*) [NormedAddCommGroup Y] (r : ℝ) :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ f : Fin n → Y, (∀ i, ‖f i‖ ≤ 1) →
    ∑ i, f i = 0 → ∃ (j : Fin n × Ports → Y) (τ : Equiv.Perm (Fin n × Ports)),
      (∀ i, ∑ k, j (i,k) = f i) ∧ (∀ e, ‖j e‖ ≤ r) ∧ ∀ e, j (τ e) = -j e

theorem retract {r s : ℝ} (flow : Flows Z r) (rs : r ≤ s)
    (incl : Y →L[ℝ] Z) (cut : Z →L[ℝ] Y) (left : ∀ y, cut (incl y) = y)
    (up : ∀ y, ‖incl y‖ ≤ ‖y‖) (down : ∀ z, ‖cut z‖ ≤ ‖z‖) : Flows Y s := by
  intro N
  obtain ⟨n,hn,h⟩ := flow N
  refine ⟨n,hn,fun f a b => ?_⟩
  obtain ⟨j,τ,u,v,w⟩ := h (fun i => incl (f i)) (fun i => (up _).trans (a i))
    (by rw [← map_sum,b,map_zero])
  exact ⟨cut ∘ j,τ,fun i => by simp only [Function.comp_apply,← map_sum,u,left],
    fun e => (down _).trans ((v e).trans rs),fun e => by simp [w]⟩

/-- The lower endpoint, not the midpoint, is used in separation. -/
def lower (C : Chart S Y) (g : X → ℝ) (x : Y) := -2*upper C g (-x)

theorem lower_zero (d : Values C g B ε) : lower C g 0 = 0 := by
  obtain ⟨p,h⟩ := C.exists_half 0 (by simp)
  have i := le_upper d h
  rw [d.zero _ (C.proj h) (C.zero h)] at i
  have j : upper C g 0 ≤ 0 := upper_le h (fun q hq => (d.zero _ (C.proj hq) (C.zero hq)).le)
  simp [lower,le_antisymm j i]

theorem lower_bound (d : Values C g B ε) (hx : ‖x‖ ≤ 1) : |lower C g x| ≤ 2*B := by
  obtain ⟨p,h⟩ := C.exists_half (-x) (by simpa using hx)
  have i := le_upper d h
  have j : upper C g (-x) ≤ B := upper_le h (fun q hq =>
    (abs_le.mp (d.data.bound _ (C.proj hq))).2)
  unfold lower
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (d.data.bound _ (C.proj h))]

theorem lower_vertex (d : Values C g B ε) (hx : ‖x‖ ≤ 1) (f : Ports → Y)
    (hf : ∀ i, ‖f i‖ ≤ 1) (sum : ∑ i, f i = (32:ℝ) • x) :
    |lower C g x - (∑ i, center C g (f i))/16| ≤ 140*ε := by
  obtain ⟨p,h⟩ := C.exists_half (-x) (by simpa using hx)
  have aux (q) (hq : C.half (-x) q) :
      |2*g q + (∑ i, center C g (f i))/16| ≤ 140*ε := by
    have a := vertex d hq (fun i => -f i) (fun i => by rw [norm_neg]; exact hf _)
      (by rw [Finset.sum_neg_distrib,sum,smul_neg])
    simpa only [center_neg,Finset.sum_neg_distrib,neg_div,sub_neg_eq_add] using a
  have u : upper C g (-x) ≤ (140*ε - (∑ i, center C g (f i))/16)/2 :=
    upper_le h (fun q hq => by linarith [abs_le.mp (aux q hq)])
  unfold lower
  rw [abs_le]
  constructor <;> linarith [le_upper d h,abs_le.mp (aux p h)]

theorem tests (flow : Flows Y (1/32)) (d : Values C g B ε) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ f : Fin n → Y, (∀ i, ‖f i‖ ≤ 1) →
      ∑ i, f i = 0 → |∑ i, lower C g (f i)| ≤ n*(140*ε) := by
  intro N
  obtain ⟨n,hn,h⟩ := flow N
  refine ⟨n,hn,fun f a b => ?_⟩
  obtain ⟨j,τ,u,v,w⟩ := h f a b
  let t := fun e => (32:ℝ) • j e
  have unit (e) : ‖t e‖ ≤ 1 := by
    unfold t
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith [v e]
  have z : ∑ i, ∑ k, center C g (t (i,k)) = 0 := by
    have eq := Equiv.sum_comp τ (fun e => center C g (t e))
    simp only [t,w,smul_neg,center_neg,Finset.sum_neg_distrib] at eq
    rw [← Fintype.sum_prod_type (fun e => center C g (t e))]
    unfold t
    linarith
  have k := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      lower_vertex d (a i) (fun k => t (i,k)) (fun _ => unit _)
        (by simp only [t,← Finset.smul_sum,u])))
  simp only [div_eq_mul_inv,Finset.sum_sub_distrib,← Finset.sum_mul,z,zero_mul,sub_zero,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k
  simpa only [mul_assoc] using k

end EMG.Tail
