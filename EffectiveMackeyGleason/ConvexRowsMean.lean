import EffectiveMackeyGleason.ConvexRows
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace EMG.ConvexRows

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}
  {C : Chart S Y} {p : X} {x : Y}

def upper (C : Chart S Y) (g : X → ℝ) (x : Y) := sSup (g '' {p | C.col 1 x p})
def center (C : Chart S Y) (g : X → ℝ) (x : Y) := (upper C g x - upper C g (-x))/2

theorem center_neg (C : Chart S Y) (g : X → ℝ) (x : Y) :
    center C g (-x) = -center C g x := by simp [center]; ring

theorem center_zero (C : Chart S Y) (g : X → ℝ) : center C g 0 = 0 := by simp [center]

theorem upper_le (a : C.col 1 x p) {b : ℝ} (h : ∀ q, C.col 1 x q → g q ≤ b) :
    upper C g x ≤ b := by
  refine csSup_le (s := g '' {q | C.col 1 x q}) ⟨g p,p,a,rfl⟩ ?_
  rintro _ ⟨q,hq,rfl⟩
  exact h q hq

theorem le_upper (d : Values C g B ε) (a : C.col 1 x p) : g p ≤ upper C g x := by
  apply le_csSup _ (show g p ∈ g '' {p | C.col 1 x p} from ⟨p,a,rfl⟩)
  refine ⟨B,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact (abs_le.mp (d.data.bound q (C.proj hq))).2

theorem center_error (d : Values C g B ε) (a : C.col 1 x p) :
    |g p-center C g x| ≤ 2*ε := by
  have step {y : Y} {r : X} (h : C.col 1 y r) : g r-center C g y ≤ 2*ε := by
    have u : upper C g (-y) ≤ 4*ε - g r := by
      apply upper_le (C.neg h)
      intro q hq
      have v := (abs_le.mp (diameter d hq (C.neg h))).2
      rw [d.neg r (C.proj h)] at v
      linarith
    unfold center
    linarith [le_upper d h]
  have t := step (C.neg a)
  rw [d.neg p (C.proj a),center_neg] at t
  exact abs_le.mpr ⟨by linarith,step a⟩

theorem center_bound (d : Values C g B ε) (hx : ‖x‖ ≤ 1) :
    |center C g x| ≤ B+2*ε := by
  obtain ⟨p,h⟩ := C.exists_col x hx
  have a := abs_le.mp (center_error d h)
  have b := abs_le.mp (d.data.bound _ (C.proj h))
  rw [abs_le]
  constructor <;> linarith

theorem half_center (d : Values C g B ε) (hx : ‖x‖ ≤ 1) :
    |2*center C g ((2:ℝ)⁻¹ • x) - center C g x| ≤ 12*ε := by
  have step (y : Y) (hy : ‖y‖ ≤ 1) :
      2*upper C g ((2:ℝ)⁻¹ • y) ≤ upper C g y + 10*ε := by
    obtain ⟨p,h⟩ := C.exists_col ((2:ℝ)⁻¹ • y) (by
      rw [norm_smul]; norm_num; linarith)
    rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply upper_le h
    intro q hq
    obtain ⟨r,hr,b⟩ := halve d hy hq
    linarith [(abs_le.mp b).2,le_upper d hr]
  have aux (y : Y) (hy : ‖y‖ ≤ 1) :
      2*center C g ((2:ℝ)⁻¹ • y) - center C g y ≤ 12*ε := by
    obtain ⟨p,h⟩ := C.exists_col ((2:ℝ)⁻¹ • y) (by
      rw [norm_smul]; norm_num; linarith)
    obtain ⟨q,hq,b⟩ := halve d hy h
    have v := le_upper d (C.neg h)
    rw [d.neg _ (C.proj h)] at v
    have t := (abs_le.mp (center_error d hq)).2
    have w : upper C g y ≤ center C g y + 2*ε :=
      upper_le hq (fun r hr => by linarith [(abs_le.mp (center_error d hr)).2])
    unfold center
    unfold center at w t
    linarith [(abs_le.mp b).2,step y hy]
  have t := aux (-x) (by simpa using hx)
  rw [smul_neg,center_neg,center_neg] at t
  exact abs_le.mpr ⟨by linarith,aux x hx⟩

def Tree (C : Chart S Y) (g : X → ℝ) (n : ℕ) (b : ℝ) :=
  ∀ (f : Fin n → Y), (∀ i, ‖f i‖ ≤ 1) → ∀ p, C.col 1 ((n:ℝ)⁻¹ • ∑ i, f i) p →
    |g p - (∑ i, center C g (f i))/n| ≤ b

theorem triple (d : Values C g B ε) : Tree C g 3 (16*ε) := by
  intro f hf p hp
  obtain ⟨r,hr,b⟩ := descend d (.inr rfl) f hf hp
  have a := (Finset.abs_sum_le_sum_abs (fun i => g (r i)-center C g (f i)) Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => center_error d (hr i)))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at a
  norm_num [abs_le] at a b ⊢
  constructor <;> linarith

theorem double_tree (d : Values C g B ε) {n : ℕ} (hn : 0 < n) {b : ℝ}
    (h : Tree C g n b) : Tree C g (2*n) (8*ε+b) := by
  intro f hf p hp
  let e : Fin 2 × Fin n ≃ Fin (2*n) := finProdFinEquiv
  let a := fun i j => f (e (i,j))
  let u := fun i => (n:ℝ)⁻¹ • ∑ j, a i j
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have hu (i) : ‖u i‖ ≤ 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hf (e (i,j)))).trans
      (by simp))
  have eq : (↑(2*n):ℝ)⁻¹ • ∑ i, f i = (↑(2:ℕ):ℝ)⁻¹ • ∑ i, u i := by
    simp only [u,a,← Finset.smul_sum,smul_smul]
    rw [← e.sum_comp f,Fintype.sum_prod_type]
    push_cast
    simp [mul_inv,mul_comm]
  rw [eq] at hp
  obtain ⟨r,hr,v⟩ := descend d (.inl rfl) u hu hp
  have t := (Finset.abs_sum_le_sum_abs
    (fun i => g (r i)-(∑ j, center C g (a i j))/n) Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => h (a i) (fun j => hf _) (r i) (hr i)))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at t
  rw [← e.sum_comp (fun i => center C g (f i)),Fintype.sum_prod_type]
  unfold a at t
  simp only [div_eq_mul_inv,← Finset.sum_mul] at t
  norm_num [abs_le] at t v ⊢
  simp only [div_eq_mul_inv,mul_inv] at v ⊢
  constructor <;> linarith

theorem vertex (d : Values C g B ε) (hx : ‖x‖ ≤ 1) (f : Fin 24 → Y)
    (hf : ∀ i, ‖f i‖ ≤ 1) (sum : ∑ i, f i = (6:ℝ) • x) :
    |center C g x - (∑ i, center C g (f i))/6| ≤ 192*ε := by
  have a : Tree C g 24 (8*ε+(8*ε+(8*ε+16*ε))) :=
    double_tree d (by decide : 0 < 12) (double_tree d (by decide : 0 < 6)
      (double_tree d (by decide : 0 < 3) (triple d)))
  have half (y : Y) (h : ‖y‖ ≤ 1) : ‖(2:ℝ)⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul]; norm_num; linarith
  obtain ⟨p,hp⟩ := C.exists_col _ (half _ (half _ hx))
  have eq : (↑(24:ℕ):ℝ)⁻¹ • ∑ i, f i = (2:ℝ)⁻¹ • (2:ℝ)⁻¹ • x := by
    rw [sum,smul_smul,smul_smul]; norm_num
  have t := a f hf p (eq.symm ▸ hp)
  obtain ⟨q,hq,u⟩ := halve d (half _ hx) hp
  obtain ⟨r,hr,v⟩ := halve d hx hq
  have z := center_error d hr
  norm_num [abs_le] at t u v z ⊢
  constructor <;> linarith

end EMG.ConvexRows
