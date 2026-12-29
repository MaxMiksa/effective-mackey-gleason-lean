import EffectiveMackeyGleason.Mirror
import EffectiveMackeyGleason.MirrorGrid

open Finset Set
noncomputable section
namespace EffectiveMackeyGleason.Mirror

theorem cast_J (s w : ℚ) :
    (MirrorGrid.J s w : ℝ) = J (s : ℝ) (w : ℝ) := by
  unfold MirrorGrid.J J
  simp
  split_ifs <;> push_cast <;> rfl

theorem cast_cost (j : ℕ) :
    (MirrorGrid.cost j : ℝ) =
    cost (MirrorGrid.T j) (fun i => (MirrorGrid.Y j i : ℝ)) -
      61*(MirrorGrid.T j : ℝ)*512/(124*(512+(j:ℝ)+1)) := by
  unfold MirrorGrid.cost cost
  push_cast
  simp only [cast_J, MirrorGrid.m]
  push_cast
  norm_num

theorem slope_le (j : ℕ) (hj : j < 512) : (MirrorGrid.T j : ℝ) ≤ 2 := by
  have ht : MirrorGrid.t j ≤ 102400 := by unfold MirrorGrid.t; omega
  have hc : (MirrorGrid.t j : ℝ) ≤ 102400 := by exact_mod_cast ht
  unfold MirrorGrid.T MirrorGrid.L
  push_cast
  linarith

theorem root_bound (x : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (he : (x:ℝ) = (v*18014398509481984)^2) :
    power v ≤ (MirrorGrid.cubeUp x : ℝ)/68719476736 := by
  have h : (x:ℝ) ≤ (MirrorGrid.cubeUp x : ℝ)^3 := by
    exact_mod_cast MirrorGrid.cubeUp_spec x
  apply power_le_of_cube hv (by positivity)
  rw [div_pow,le_div_iff₀ (by norm_num)]
  exact le_trans (le_of_eq (by rw [he]; ring)) h

theorem upper_le_Y (j i : ℕ) (hj : j < 512) (hi : i < 512) :
    upper j (i / (512 : ℝ)) ≤ (MirrorGrid.Y j i : ℝ) := by
  have hji : j*i ≤ 262144 :=
    (Nat.mul_le_mul (show j ≤ 512 by omega) (show i ≤ 512 by omega)).trans (by decide)
  have hji' : (j:ℝ)*i ≤ 262144 := by exact_mod_cast hji
  have hi' : (i:ℝ) ≤ 512 := by exact_mod_cast hi.le
  have ha := root_bound (MirrorGrid.a j i) ((1+i/512)*(1-j/512*(i/512)))
    (mul_nonneg (by positivity) (by linarith)) (by
      change (((512+i)*(262144-j*i)*134217728 * ((512+i)*(262144-j*i)*134217728) : ℕ) : ℝ) = _
      push_cast [Nat.cast_sub hji]
      ring)
  have hb := root_bound (MirrorGrid.b j i) ((1-i/512)*(1+((j:ℝ)+1)/512*(i/512)))
    (mul_nonneg (by linarith) (by positivity)) (by
      change (((512-i)*(262144+(j+1)*i)*134217728 * ((512-i)*(262144+(j+1)*i)*134217728) : ℕ) : ℝ) = _
      push_cast [Nat.cast_sub hi.le]
      ring)
  unfold upper MirrorGrid.Y MirrorGrid.scale
  push_cast
  linarith only [ha,hb]

theorem grid_cell (j : ℕ) (hj : j < 512) : GridCell j := by
  refine ⟨MirrorGrid.T j,fun i => MirrorGrid.Y j i,?_,slope_le j hj,?_,
    fun i _ hi => upper_le_Y j i hj hi,?_⟩
  · exact_mod_cast MirrorGrid.T_pos j
  · simp [MirrorGrid.Y_zero]
  · rw [← cast_cost]
    have hle : (MirrorGrid.cost j : ℝ) ≤ ((87301/100000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (MirrorGrid.grid_bound j hj)
    push_cast at hle
    exact hle

theorem grid_verified : Grid := by
  intro j hj
  exact ⟨grid_cell j (by omega), grid_cell _ (by omega)⟩

theorem spectral_contraction_verified {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {δ η : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hη : 0 ≤ η)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hm : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/62 + η) :
    ∑ i, w i * potential (A i) ≤
      87301/100000*h r + (1-87301/100000)*h δ + η/(2*δ) :=
  spectral_contraction grid_verified hr hd hd1 hη w q hw hs A L tails hm hq

theorem sampled_contraction_verified {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/62 + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * sample m (A i) ≤ 87301/100000*h r + 2/(m:ℝ) :=
  sampled_contraction grid_verified hr hm w q hw hs A L tails hmom hq

theorem common_cut_verified {X Z ι κ : Type*} [AddCommGroup Z] [Module ℝ Z]
    [Fintype ι] [Fintype κ] {m : ℕ} (hm : 0 < m)
    (eval : X → Z →ₗ[ℝ] ℝ) (fee : Z →ₗ[ℝ] ℝ)
    (positive : ∀ z, (∀ x, 0 ≤ eval x z) → 0 ≤ fee z)
    (unit old : Z) (next : ι → Z) (hu : ∀ x, eval x unit = 1)
    (w : ι → ℝ) (c : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hc : ∑ j, |c j| ≤ 1) (r : X → κ → ℝ) (hr : ∀ x j, r x j ∈ Icc (0:ℝ) 1)
    (q : X → κ → ι → ℝ) (A L : X → κ → ι → ℝ → ℝ)
    (tails : ∀ x j i, Tails (r x j) (A x j i) (L x j i))
    (hmom : ∀ x j i, moment (r x j) (A x j i) = (r x j*(1-r x j)-q x j i)/2)
    (hq : ∀ x j, ∑ i, w i*q x j i ≤ r x j*(1-r x j)/62 + 1/(4*(m:ℝ)^3))
    (ho : ∀ x, eval x old = ∑ j, |c j| * h (r x j))
    (hn : ∀ x i, eval x (next i) = ∑ j, |c j| * sample m (A x j i)) :
    ∃ i, fee (next i) ≤ 87301/100000*fee old + 2*fee unit/(m:ℝ) := by
  let b : Z := (87301/100000 : ℝ) • old + (2/(m:ℝ)) • unit
  have hz : 0 ≤ fee (b - ∑ i, w i • next i) := by
    apply positive
    intro x
    simp only [b,map_sub,map_sum,map_smul,map_add,smul_eq_mul,hu,ho,hn,mul_one,sub_nonneg]
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ j, |c j| * ∑ i, w i * sample m (A x j i) := by
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ j, |c j| * (87301/100000*h (r x j) + 2/(m:ℝ)) := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (sampled_contraction_verified (hr x j) hm w (q x j)
          hw hs _ _ (tails x j) (hmom x j) (hq x j)) (abs_nonneg _)
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib,← sum_mul]
        apply add_le_add
        · exact sum_le_sum (fun j _ => le_of_eq (by ring))
        · simpa using mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 2/m)
  simp only [b,map_sub,map_sum,map_smul,map_add,smul_eq_mul,sub_nonneg] at hz
  by_contra! h
  have ex : ∃ i, 0 < w i := by
    by_contra! hn'
    have he := sum_nonpos (s := univ) (fun i _ => hn' i)
    linarith
  obtain ⟨i,hi⟩ := ex
  let d := 87301/100000*fee old + 2*fee unit/(m:ℝ)
  have hlt : ∑ i, w i*d < ∑ i, w i * fee (next i) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩
  rw [← sum_mul,hs,one_mul] at hlt
  unfold d at hlt
  linarith [show 2*fee unit/(m:ℝ) = 2/(m:ℝ)*fee unit by ring]
