import EffectiveMackeyGleason.MirrorLink
import EffectiveMackeyGleason.FineMirror
import EffectiveMackeyGleason.FineGrid

open Finset Set
noncomputable section
namespace EffectiveMackeyGleason.FineMirror

open EffectiveMackeyGleason.Mirror (power power_le_of_cube cast_J h F Tails moment potential sample)

theorem cast_cost (j : ℕ) :
    (FineGrid.cost j : ℝ) =
    cost (FineGrid.T j) (fun i => (FineGrid.Y j i : ℝ)) -
      127*(FineGrid.T j : ℝ)*1024/(256*(1024+(j:ℝ)+1)) := by
  unfold FineGrid.cost cost
  push_cast
  simp only [cast_J, FineGrid.m]
  push_cast
  norm_num

theorem slope_le (j : ℕ) (hj : j < 1024) : (FineGrid.T j : ℝ) ≤ 2 := by
  have ht : FineGrid.t j ≤ 204800 := by unfold FineGrid.t; omega
  have hc : (FineGrid.t j : ℝ) ≤ 204800 := by exact_mod_cast ht
  unfold FineGrid.T FineGrid.L
  push_cast
  linarith

theorem root_bound (x : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (he : (x:ℝ) = (v*1152921504606846976)^2) :
    power v ≤ (MirrorGrid.cubeUp x : ℝ)/1099511627776 := by
  have h : (x:ℝ) ≤ (MirrorGrid.cubeUp x : ℝ)^3 := by
    exact_mod_cast MirrorGrid.cubeUp_spec x
  apply power_le_of_cube hv (by positivity)
  rw [div_pow,le_div_iff₀ (by norm_num)]
  exact le_trans (le_of_eq (by rw [he]; ring)) h

theorem upper_le_Y (j i : ℕ) (hj : j < 1024) (hi : i < 1024) :
    upper j (i / (1024 : ℝ)) ≤ (FineGrid.Y j i : ℝ) := by
  have hji : j*i ≤ 1048576 :=
    (Nat.mul_le_mul (show j ≤ 1024 by omega) (show i ≤ 1024 by omega)).trans (by decide)
  have hji' : (j:ℝ)*i ≤ 1048576 := by exact_mod_cast hji
  have hi' : (i:ℝ) ≤ 1024 := by exact_mod_cast hi.le
  have ha := root_bound (FineGrid.a j i) ((1+i/1024)*(1-j/1024*(i/1024)))
    (mul_nonneg (by positivity) (by linarith)) (by
      change (((1024+i)*(1048576-j*i)*1073741824 * ((1024+i)*(1048576-j*i)*1073741824) : ℕ) : ℝ) = _
      push_cast [Nat.cast_sub hji]
      ring)
  have hb := root_bound (FineGrid.b j i) ((1-i/1024)*(1+((j:ℝ)+1)/1024*(i/1024)))
    (mul_nonneg (by linarith) (by positivity)) (by
      change (((1024-i)*(1048576+(j+1)*i)*1073741824 * ((1024-i)*(1048576+(j+1)*i)*1073741824) : ℕ) : ℝ) = _
      push_cast [Nat.cast_sub hi.le]
      ring)
  unfold upper FineGrid.Y FineGrid.scale
  push_cast
  linarith only [ha,hb]

theorem grid_cell (j : ℕ) (hj : j < 1024) : GridCell j := by
  refine ⟨FineGrid.T j,fun i => FineGrid.Y j i,?_,slope_le j hj,?_,
    fun i _ hi => upper_le_Y j i hj hi,?_⟩
  · exact_mod_cast FineGrid.T_pos j
  · simp [FineGrid.Y_zero]
  · rw [← cast_cost]
    have hle : (FineGrid.cost j : ℝ) ≤ ((870015/1000000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (FineGrid.grid_bound j hj)
    push_cast at hle
    exact hle

theorem grid_verified : Grid := grid_cell

/-- The exact maximum, not its piecewise affine majorant. -/
def maximum (k T u : ℝ) :=
  sSup ((fun x => F k x + T*u*x) '' Icc (0:ℝ) 1)

theorem maximum_spec (k T u : ℝ) :
    IsGreatest ((fun x => F k x + T*u*x) '' Icc (0:ℝ) 1) (maximum k T u) := by
  have hc : Continuous (fun x => F k x + T*u*x) := by
    unfold F power
    fun_prop (disch := norm_num)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  have hg : IsGreatest ((fun y => F k y + T*u*y) '' Icc (0:ℝ) 1) (F k x + T*u*x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  rw [maximum,hg.csSup_eq]
  exact hg

theorem maximum_mono (k : ℝ) {T : ℝ} (ht : 0 ≤ T) : Monotone (maximum k T) := by
  intro u v huv
  obtain ⟨x,hx,he⟩ := (maximum_spec k T u).1
  rw [← he]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left huv ht) hx.1)) ((maximum_spec k T v).2 ⟨x,hx,rfl⟩)

/-- Both endpoints of every parameter cell are included. -/
theorem maximum_integral_cell {j : ℕ} (hj : j < 1024) {k : ℝ}
    (hl : (j:ℝ)/1024 ≤ k) (hr : k ≤ ((j:ℝ)+1)/1024) :
    (∫ u in (0:ℝ)..1, maximum k (FineGrid.T j) u) -
      127*(FineGrid.T j : ℝ)/(256*(1+k)) < 870015/1000000 := by
  let T : ℝ := FineGrid.T j
  let Y := fun i => (FineGrid.Y j i : ℝ)
  have ht : 0 < T := Rat.cast_pos.mpr (FineGrid.T_pos j)
  have hk : k ∈ Icc (0:ℝ) 1 := by
    have hj' : (j:ℝ) + 1 ≤ 1024 := by exact_mod_cast hj
    exact ⟨(by positivity : (0:ℝ) ≤ j/1024).trans hl, by linarith⟩
  have hI : (∫ u in (0:ℝ)..1, maximum k T u) ≤ cost T Y := by
    rw [← envelope_integral ht]
    apply intervalIntegral.integral_mono_on zero_le_one
      (maximum_mono k ht.le).intervalIntegrable ((envelope_continuous T Y).intervalIntegrable _ _)
    intro u hu
    obtain ⟨x,hx,he⟩ := (maximum_spec k T u).1
    rw [← he]
    exact envelope_bound hk hl hr hx hu.1 ht (by simp [Y,FineGrid.Y_zero])
      (fun i _ hi => upper_le_Y j i hj hi)
  have hc : (FineGrid.cost j : ℝ) < ((870015/1000000 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr (FineGrid.grid_bound_strict j hj)
  rw [cast_cost] at hc
  push_cast at hc
  refine lt_of_le_of_lt (sub_le_sub hI ?_) hc
  have hk0 := hk.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  change 127*T*1024*(256*(1+k)) ≤ 127*T*(256*(1024+(j:ℝ)+1))
  linarith [mul_le_mul_of_nonneg_left hr ht.le]

theorem maximum_integral_verified {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 2 ∧
      (∫ u in (0:ℝ)..1, maximum k T u) - 127*T/(256*(1+k)) < 870015/1000000 := by
  obtain ⟨j,hj,hl,hr⟩ := mesh_index hk
  exact ⟨FineGrid.T j, Rat.cast_pos.mpr (FineGrid.T_pos j), slope_le j hj,
    maximum_integral_cell hj hl hr⟩

theorem spectral_contraction_verified {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {δ η : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hη : 0 ≤ η)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hm : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128 + η) :
    ∑ i, w i * potential (A i) ≤
      870015/1000000*h r + (1-870015/1000000)*h δ + η/(2*δ) :=
  spectral_contraction grid_verified hr hd hd1 hη w q hw hs A L tails hm hq

theorem sampled_contraction_verified {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128 + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * sample m (A i) ≤ 870015/1000000*h r + 2/(m:ℝ) :=
  sampled_contraction grid_verified hr hm w q hw hs A L tails hmom hq

open Filter Topology

/-- No small-mass cutoff is needed in the conclusion when the centered
quadratic average satisfies its bound without additive error. -/
theorem spectral_contraction_exact {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hm : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128) :
    ∑ i, w i * potential (A i) ≤ 870015/1000000*h r := by
  let b := fun δ : ℝ => 870015/1000000*h r + (1-870015/1000000)*h δ
  have hc : Continuous b := by unfold b h power; fun_prop (disch := norm_num)
  have hz : b 0 = 870015/1000000*h r := by
    have h0 : h 0 = 0 := by simp [h,power,Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0)]
    simp [b,h0]
  rw [← hz]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with δ hd hu
  simpa [b] using spectral_contraction_verified hr hd (le_of_lt hu) (le_refl (0:ℝ))
    w q hw hs A L tails hm (by simpa using hq)

theorem sampled_contraction_exact {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128) :
    ∑ i, w i * sample m (A i) ≤ 870015/1000000*h r + 1/(2*(m:ℝ)) := by
  have hh := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left ((tails i).right_grid hm) (hw i))
  simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul] at hh
  exact hh.trans (add_le_add_right
    (spectral_contraction_exact hr w q hw hs A L tails hmom hq) _)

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
    (hq : ∀ x j, ∑ i, w i*q x j i ≤ r x j*(1-r x j)/128 + 1/(4*(m:ℝ)^3))
    (ho : ∀ x, eval x old = ∑ j, |c j| * h (r x j))
    (hn : ∀ x i, eval x (next i) = ∑ j, |c j| * sample m (A x j i)) :
    ∃ i, fee (next i) ≤ 870015/1000000*fee old + 2*fee unit/(m:ℝ) := by
  let b : Z := (870015/1000000 : ℝ) • old + (2/(m:ℝ)) • unit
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
      _ ≤ ∑ j, |c j| * (870015/1000000*h (r x j) + 2/(m:ℝ)) := by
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
  let d := 870015/1000000*fee old + 2*fee unit/(m:ℝ)
  have hlt : ∑ i, w i*d < ∑ i, w i * fee (next i) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩
  rw [← sum_mul,hs,one_mul] at hlt
  unfold d at hlt
  linarith [show 2*fee unit/(m:ℝ) = 2/(m:ℝ)*fee unit by ring]


end EffectiveMackeyGleason.FineMirror
