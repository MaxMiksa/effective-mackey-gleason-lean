import EffectiveMackeyGleason.FinitePlane

noncomputable section
namespace EMG.FinitePlane
open Operator Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {n : ℕ}
set_option maxHeartbeats 1300000

def mixed (x y : Vec n) : Mat n := fun i j =>
  (x i * star (y j) + y i * star (x j)) / 2

def sym (x y : Vec n) : sa (Mat n) :=
  ⟨mixed x y,by
    change star (mixed x y) = mixed x y
    ext i j : 2
    simp [mixed,Matrix.star_apply,add_comm,mul_comm]⟩

theorem sym_swap (x y : Vec n) : sym x y = sym y x := by
  apply Subtype.ext
  ext i j : 2
  simp [sym,mixed,add_comm]

theorem sym_self (x : Vec n) : sym x x = form x := by
  apply Subtype.ext
  ext i j : 2
  simp [sym,mixed,form,ray]

theorem sym_combine (x z y : Vec n) (c : ℝ) :
    sym (x + c • z) y = sym x y + c • sym z y := by
  apply Subtype.ext
  change (sym _ _).val = (sym x y).val + c • (sym z y).val
  ext i j : 2
  simp [sym,mixed,Complex.real_smul]
  ring

theorem sym_diff (x y : Vec n) :
    (4:ℝ) • sym x y = form (x+y) - form (x-y) := by
  apply Subtype.ext
  change (4:ℝ) • (sym x y).val = (form (x+y)).val - (form (x-y)).val
  ext i j : 2
  simp [sym,mixed,form,ray,Complex.real_smul]
  ring

def polar (g : Vec n → ℝ) (x y : Vec n) := (g (x+y) - g (x-y))/4

variable {g : Vec n → ℝ} {r : ℝ}

theorem polar_close (hr : 0 ≤ r) {V : Submodule ℂ (Vec n)} (φ : sa (Mat n) →L[ℝ] ℝ)
    (h : ∀ v ∈ V, |g v - φ (form v)| ≤ r*‖v‖^2)
    {x y : Vec n} (hx : x ∈ V) (hy : y ∈ V) (ax : ‖x‖ ≤ 1) (ay : ‖y‖ ≤ 1) :
    |polar g x y - φ (sym x y)| ≤ r := by
  have e := congrArg φ (sym_diff x y)
  rw [map_smul,smul_eq_mul,map_sub] at e
  have k : ‖x+y‖^2 + ‖x-y‖^2 ≤ 4 := by
    simp only [sq]
    rw [parallelogram_law_with_norm ℝ]
    nlinarith [norm_nonneg x,norm_nonneg y]
  unfold polar
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (h _ (V.add_mem hx hy)), abs_le.mp (h _ (V.sub_mem hx hy)),
    mul_le_mul_of_nonneg_left k hr]

def Step (F : Vec n → Vec n → ℝ) (r : ℝ) :=
  ∀ (x z y : Vec n) (c : ℝ), ‖x‖ ≤ 1 → ‖z‖ ≤ 1 → ‖y‖ ≤ 1 →
    ‖x+c • z‖ ≤ 1 → |c| ≤ 1 → |F (x+c • z) y - (F x y + c*F z y)| ≤ 3*r

theorem local_step (hr : 0 ≤ r) (a : QuadraticFit g r) :
    Step (polar g) r ∧ Step (fun x y => polar g y x) r := by
  have main (F : Vec n → Vec n → ℝ)
      (b : ∀ (V : Submodule ℂ (Vec n)) (φ : sa (Mat n) →L[ℝ] ℝ),
        (∀ v ∈ V, |g v - φ (form v)| ≤ r*‖v‖^2) →
        ∀ x ∈ V, ∀ y ∈ V, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |F x y - φ (sym x y)| ≤ r) :
      Step F r := by
    intro x z y c hx hz hy ht hc
    let V := Submodule.span ℂ ({x,z,y} : Set (Vec n))
    obtain ⟨φ,h⟩ := a x z y
    have u : x ∈ V := Submodule.subset_span (by simp)
    have v : z ∈ V := Submodule.subset_span (by simp)
    have w : y ∈ V := Submodule.subset_span (by simp)
    have t : x + c • z ∈ V := V.add_mem u (by
      rw [← Complex.coe_smul]
      exact V.smul_mem _ v)
    have h₁ := b V φ h _ t _ w ht hy
    have h₂ := b V φ h _ u _ w hx hy
    have h₃ : |c * (F z y - φ (sym z y))| ≤ r := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (b V φ h _ v _ w hz hy) (abs_nonneg _)).trans
        (mul_le_of_le_one_left hr hc)
    rw [sym_combine,map_add,map_smul,smul_eq_mul] at h₁
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]
  exact ⟨main _ fun _ φ h _ u _ v hx hy => polar_close hr φ h u v hx hy,
    main _ fun _ φ h x u y v hx hy => by
      rw [sym_swap]
      exact polar_close hr φ h v u hy hx⟩

theorem diagonal_error (hr : 0 ≤ r) (a : QuadraticFit g r) (x : Vec n) (hx : ‖x‖ = 1) :
    |g x - polar g x x| ≤ 2*r := by
  obtain ⟨φ,h⟩ := a x x x
  have u : x ∈ Submodule.span ℂ ({x,x,x} : Set (Vec n)) := Submodule.subset_span (by simp)
  have e := polar_close hr φ h u u hx.le hx.le
  rw [sym_self] at e
  have h₁ := h x u
  rw [hx,one_pow,mul_one] at h₁
  exact (abs_sub_le _ _ _).trans (by rw [abs_sub_comm (φ (form x))]; linarith)

end EMG.FinitePlane
