import EffectiveMackeyGleason.Spectral

noncomputable section
namespace EMG
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def QG (S : Spectrum X) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {μ B ε}, Data S μ B ε → ∃ φ, Fits S μ φ (C * ε)

def Kzero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ {F : X → ℝ} {B q : ℝ}, Homog F → Growth F B → 0 ≤ q → Quasi F q →
    ∃ φ : X →L[ℝ] ℝ, Growth (fun x => F x - φ x) (K * q)

def LiftBound (S : Spectrum X) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {μ B ε}, Data S μ B ε → MaxBound (lift S μ) (C * ε)

variable {S : Spectrum X} {C K B q : ℝ} {F : X → ℝ}

theorem homog_zero (h : Homog F) : F 0 = 0 := by simpa using h 0 0

theorem homog_neg (h : Homog F) (x : X) : F (-x) = -F x := by simpa using h (-1) x

theorem ball_growth (h : Homog F) (b : ∀ x, ‖x‖ ≤ 1 → |F x| ≤ B) : Growth F B := by
  intro x
  by_cases hz : x = 0
  · simp [hz, homog_zero h]
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr hz
  have H := b (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_cancel₀ hx.ne'])
  rw [h, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ hx] at H
  rwa [mul_comm B]

omit [NormedSpace ℝ X] in
theorem max_to_quasi (h : MaxBound F q) (hq : 0 ≤ q) : Quasi F q := by
  intro x y
  exact (h x y).trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))) hq)

theorem restrict_fit {μ : X → ℝ} {ε : ℝ} (d : Data S μ B ε) {φ : X →L[ℝ] ℝ}
    (h : Growth (fun x => lift S μ x - φ x) C) (hc : 0 ≤ C) : Fits S μ φ C := by
  intro p hp
  rw [← lift_proj d hp]
  exact (h p).trans (mul_le_of_le_one_right hc (S.unit hp))

theorem qg_of_kzero (l : LiftBound S C) (k : Kzero X K) : QG S (C * K) := by
  refine ⟨mul_nonneg l.1 k.1, ?_⟩
  intro μ B ε d
  have hc := mul_nonneg l.1 d.error_nonneg
  obtain ⟨φ, hf⟩ := k.2 (lift_homog d) (lift_growth d) hc (max_to_quasi (l.2 d) hc)
  refine ⟨φ, ?_⟩
  rw [mul_comm C, mul_assoc]
  exact restrict_fit d hf (mul_nonneg k.1 hc)

theorem binary_peeling (h : Homog F) (b : Growth F B) (hq : 0 ≤ q) (a : Quasi F q)
    (p : ∀ x, S.proj x → |F x| ≤ C) :
    ∀ x, S.positive x → ‖x‖ ≤ 1 → |F x| ≤ C + 2 * q := by
  let V := {r : ℝ | ∃ x, S.positive x ∧ ‖x‖ ≤ 1 ∧ r = |F x|}
  have vb : BddAbove V := by
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨x, _, hx, rfl⟩
    exact (b x).trans ((mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg x)).trans
      (mul_le_of_le_one_right (le_max_right B 0) hx))
  have step : ∀ r ∈ V, r ≤ (C + sSup V + 2*q) / 2 := by
    rintro _ ⟨x, hx, ux, rfl⟩
    obtain ⟨z,y,hz,hy,uy,rfl⟩ := S.peel x hx ux
    have hy' : |F y| ≤ sSup V := le_csSup vb ⟨y,hy,uy,rfl⟩
    have hd := (a z y).trans (mul_le_mul_of_nonneg_left (add_le_add (S.unit hz) uy) hq)
    unfold defect at hd
    rw [h, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have hp := abs_le.mp (p z hz)
    have hh := abs_le.mp hy'
    have H := abs_le.mp hd
    have : |F (z + y)| ≤ C + sSup V + 2*q := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  intro x hx ux
  have mem : |F x| ∈ V := ⟨x,hx,ux,rfl⟩
  linarith [le_csSup vb mem, csSup_le (show V.Nonempty from ⟨_,mem⟩) step]

theorem residual_growth (h : Homog F) (b : Growth F B) (hq : 0 ≤ q) (a : Quasi F q)
    (p : ∀ x, S.proj x → |F x| ≤ C) : Growth F (6 * q + 2 * C) := by
  apply ball_growth h
  intro x hx
  obtain ⟨y,z,hy,hz,uy,uz,rfl⟩ := S.split x hx
  have pe := binary_peeling h b hq a p
  have Y := abs_le.mp (pe y hy uy)
  have Z := abs_le.mp (pe z hz uz)
  have H := (a y (-z)).trans (mul_le_mul_of_nonneg_left
    (add_le_add uy (show ‖-z‖ ≤ 1 by rwa [norm_neg])) hq)
  rw [defect, homog_neg h, ← sub_eq_add_neg] at H
  have H' := abs_le.mp H
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem kzero_of_qg (k : QG S C) : Kzero X (6 + 4 * C) := by
  refine ⟨by linarith [k.1], ?_⟩
  intro F B q h b hq a
  have d : Data S F (max B 0) (2*q) := by
    refine ⟨le_max_right _ _, by positivity, homog_zero h, ?_, ?_⟩
    · intro x hx
      exact (b x).trans ((mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg x)).trans
        (mul_le_of_le_one_right (le_max_right B 0) (S.unit hx)))
    · intro x y hx hy _
      exact (a x y).trans (by nlinarith [S.unit hx, S.unit hy])
  obtain ⟨φ, hf⟩ := k.2 d
  let R := fun x => F x - φ x
  have hr : Homog R := by
    intro t x
    simp only [R, h t x, map_smul, smul_eq_mul, mul_sub]
  have br : Growth R (B + ‖φ‖) := by
    intro x
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (b x) (by simpa [Real.norm_eq_abs] using φ.le_opNorm x))
  have ar : Quasi R q := by
    intro x y
    have eq : defect R x y = defect F x y := by simp only [defect, R, map_add]; ring
    rw [eq]
    exact a x y
  refine ⟨φ, ?_⟩
  rw [show (6 + 4*C)*q = 6*q + 2*(C*(2*q)) by ring]
  exact residual_growth (S := S) hr br hq ar hf

theorem qg_iff_kzero (l : LiftBound S C) : (∃ Q, QG S Q) ↔ ∃ K, Kzero X K := by
  constructor
  · rintro ⟨Q,h⟩
    exact ⟨_, kzero_of_qg h⟩
  · rintro ⟨A,h⟩
    exact ⟨_, qg_of_kzero l h⟩

end EMG
