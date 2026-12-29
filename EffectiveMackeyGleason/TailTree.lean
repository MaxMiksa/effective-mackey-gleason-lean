import EffectiveMackeyGleason.TailRows
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
namespace EMG.Tail
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}
  {C : Chart S Y} {p : X} {x : Y}

def avg {n : ℕ} (f : Fin n → Y) := (n:ℝ)⁻¹ • ∑ i, f i

theorem avg_unit {n : ℕ} (hn : 0 < n) (f : Fin n → Y) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖avg f‖ ≤ 1 := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  unfold avg
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans (by simp))

def Tree (C : Chart S Y) (g : X → ℝ) (n : ℕ) (b : ℝ) :=
  ∀ f : Fin n → Y, (∀ i, ‖f i‖ ≤ 1) → ∀ p, C.full (avg f) p →
    |g p - 2*((∑ i, center C g (f i))/n)| ≤ b

theorem pair_tree (d : Values C g B ε) : Tree C g 2 (6*ε) := by
  intro f h p hp
  have e : avg f = mid (f 0) (f 1) := by simp [avg,mid,Fin.sum_univ_two]
  rw [e] at hp
  have t := last_pair d (h 0) (h 1) hp
  rw [Fin.sum_univ_two]
  push_cast
  convert t using 2
  ring

theorem double_tree (d : Values C g B ε) {n : ℕ} (hn : 0 < n) {b : ℝ}
    (h : Tree C g n b) : Tree C g (2*n) (8*ε+b) := by
  intro f hf p hp
  let e : Fin 2 × Fin n ≃ Fin (2*n) := finProdFinEquiv
  let a := fun i j => f (e (i,j))
  have hu (i) := avg_unit hn (a i) (fun j => hf _)
  have eq : avg f = mid (avg (a 0)) (avg (a 1)) := by
    unfold avg mid
    rw [← e.sum_comp f,Fintype.sum_prod_type,Fin.sum_univ_two]
    push_cast
    simp only [a,← smul_add,smul_smul,mul_inv]
  rw [eq] at hp
  obtain ⟨q,r,hq,hr,v⟩ := descend d (hu 0) (hu 1) hp
  have i := abs_le.mp (h (a 0) (fun _ => hf _) q hq)
  have j := abs_le.mp (h (a 1) (fun _ => hf _) r hr)
  rw [← e.sum_comp (fun i => center C g (f i)),Fintype.sum_prod_type,Fin.sum_univ_two]
  push_cast
  unfold a at i j
  rw [abs_le] at v ⊢
  simp only [div_eq_mul_inv,mul_inv] at i j ⊢
  constructor <;> linarith only [i,j,v]

theorem leaves (d : Values C g B ε) (f : Fin 32 → Y) (h : ∀ i, ‖f i‖ ≤ 1)
    (hp : C.full (avg f) p) :
    |g p - (∑ i, center C g (f i))/16| ≤ 38*ε := by
  have t : Tree C g 32 (8*ε+(8*ε+(8*ε+(8*ε+6*ε)))) :=
    double_tree d (by decide : 0 < 16) (double_tree d (by decide : 0 < 8)
      (double_tree d (by decide : 0 < 4) (double_tree d (by decide : 0 < 2) (pair_tree d))))
  have u := t f h p hp
  push_cast at u
  rw [abs_le] at u ⊢
  constructor <;> linarith

abbrev Ports := Fin 3 × Fin 32

theorem vertex (d : Values C g B ε) (hp : C.half x p) (f : Ports → Y)
    (hf : ∀ i, ‖f i‖ ≤ 1) (sum : ∑ i, f i = (32:ℝ) • x) :
    |2*g p - (∑ i, center C g (f i))/16| ≤ 140*ε := by
  let a := fun i j => f (i,j)
  let u := fun i => avg (a i)
  have hu (i) : ‖u i‖ ≤ 1 := avg_unit (by decide) _ (fun j => hf _)
  have neg : ‖-u 0‖ ≤ 1 := by rw [norm_neg]; exact hu 0
  have eq : mid x (-u 0) = mid (u 1) (u 2) := by
    have t : ∑ i, u i = x := by
      simp only [u,avg,a,← Finset.smul_sum,← Fintype.sum_prod_type,sum,smul_smul]
      norm_num
    rw [Fin.sum_univ_three] at t
    unfold mid
    rw [← t]
    module
  obtain ⟨q,r,hq,hr,k⟩ := C.extend hp _ neg
  rw [eq] at hr
  obtain ⟨s,hs,v⟩ := rescale d neg hq
  obtain ⟨b,c,hb,hc,w⟩ := descend d (hu 1) (hu 2) hr
  have z : avg (fun j => -a 0 j) = -u 0 := by simp [u,avg,Finset.sum_neg_distrib]
  have i := leaves d (fun j => -a 0 j) (fun j => by rw [norm_neg]; exact hf _) (z.symm ▸ hs)
  simp only [center_neg,Finset.sum_neg_distrib] at i
  have j := leaves d (a 1) (fun _ => hf _) hb
  have l := leaves d (a 2) (fun _ => hf _) hc
  have m := abs_le.mp (exchange d k)
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  unfold a at i j l
  rw [abs_le] at i j l v w ⊢
  constructor <;> linarith only [i,j,l,v,w,m]

end EMG.Tail
