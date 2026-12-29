import EffectiveMackeyGleason.Mirror

/-!
A fine envelope for the mirror profile. The comparison with spectral
tails, the reflection identity and the variation estimate are independent
of mesh size. Only the supporting line and its applications change.
-/

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.FineMirror

open EffectiveMackeyGleason.Mirror (power h F J F_antitone integral_J
  side side_facts h_nonneg h_le_half Tails potential moment sample small_mass)

def upper (j : ℕ) (x : ℝ) :=
  (power ((1+x)*(1-j/1024*x)) + power ((1-x)*(1+((j : ℝ)+1)/1024*x))) / 2
def cost (T : ℝ) (Y : ℕ → ℝ) :=
  1 + T/2048 + (∑ i ∈ range 1023, J T (1024*(Y i - Y (i+1))))/1024
def GridCell (j : ℕ) : Prop :=
  ∃ (T : ℝ) (Y : ℕ → ℝ), 0 < T ∧ T ≤ 2 ∧ Y 0 = 1 ∧
    (∀ i : ℕ, 0 < i → i < 1024 → upper j (i / (1024 : ℝ)) ≤ Y i) ∧
    cost T Y - 127*T*1024/(256*(1024 + (j : ℝ) + 1)) ≤ 870015/1000000

def envelope (T : ℝ) (Y : ℕ → ℝ) (u : ℝ) :=
  1 + T*u/1024 + (∑ i ∈ range 1023, max (T*u - 1024*(Y i - Y (i+1))) 0)/1024

theorem envelope_continuous (T : ℝ) (Y : ℕ → ℝ) : Continuous (envelope T Y) := by
  exact Continuous.add (by fun_prop : Continuous (fun u : ℝ => 1 + T*u/1024))
    ((continuous_finset_sum _ (fun i _ => (by fun_prop : Continuous
      (fun u : ℝ => max (T*u - 1024*(Y i - Y (i+1))) 0)))).div_const _)

theorem envelope_integral {T : ℝ} (hT : 0 < T) (Y : ℕ → ℝ) :
    (∫ u in (0:ℝ)..1, envelope T Y u) = cost T Y := by
  let f := fun (i : ℕ) (u : ℝ) => max (T*u - 1024*(Y i - Y (i+1))) 0
  have hi : ∀ i ∈ range 1023, IntervalIntegrable (f i) volume 0 1 :=
    fun i _ => (by unfold f; fun_prop : Continuous (f i)).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun u => (∑ i ∈ range 1023, f i u)/1024) volume 0 1 :=
    ((continuous_finset_sum _ (fun i _ => (by unfold f; fun_prop : Continuous (f i)))).div_const _).intervalIntegrable _ _
  have ht := (by fun_prop : Continuous (fun u : ℝ => T*u/1024)).intervalIntegrable (μ := volume) 0 1
  unfold envelope cost
  rw [integral_add (intervalIntegrable_const.add ht) hs, integral_add intervalIntegrable_const ht,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_div, integral_finset_sum hi]
  simp only [f, integral_J hT]
  ring

theorem mesh_index {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : ℕ, i < 1024 ∧ (i:ℝ)/1024 ≤ x ∧ x ≤ ((i:ℝ)+1)/1024 := by
  obtain ⟨h0,h1⟩ := hx
  rcases h1.eq_or_lt with e | hl
  · exact ⟨1023, by decide, by rw [e]; norm_num, by rw [e]; norm_num⟩
  refine ⟨⌊1024*x⌋₊, ?_, ?_, ?_⟩
  · exact Nat.floor_lt (by positivity) |>.mpr (by norm_num; linarith)
  · linarith [Nat.floor_le (show 0 ≤ 1024*x by positivity)]
  · linarith [Nat.lt_floor_add_one (1024*x)]

theorem F_le_upper {j : ℕ} {k x : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (hl : (j:ℝ)/1024 ≤ k) (hr : k ≤ ((j:ℝ)+1)/1024) (hx : x ∈ Icc (0:ℝ) 1) :
    F k x ≤ upper j x := by
  obtain ⟨h0,h1⟩ := hx
  obtain ⟨hk0,hk1⟩ := hk
  unfold F upper power
  gcongr
  · exact mul_nonneg (by linarith) (by nlinarith)
  · exact mul_nonneg (by linarith) (by positivity)
  · linarith

theorem envelope_bound {j : ℕ} {k x u T : ℝ} {Y : ℕ → ℝ}
    (hk : k ∈ Icc (0:ℝ) 1) (hl : (j:ℝ)/1024 ≤ k) (hr : k ≤ ((j:ℝ)+1)/1024)
    (hx : x ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) (ht : 0 < T) (h0 : Y 0 = 1)
    (hy : ∀ i : ℕ, 0 < i → i < 1024 → upper j (i / (1024 : ℝ)) ≤ Y i) :
    F k x + T*u*x ≤ envelope T Y u := by
  obtain ⟨i,hi,hi0,hi1⟩ := mesh_index hx
  have hf : F k x ≤ Y i := by
    apply (F_antitone hk (by positivity) hi0 hx.2).trans
    by_cases e : i = 0
    · simp [e,F,power,h0]
    exact (F_le_upper hk hl hr ⟨by positivity,hi0.trans hx.2⟩).trans (hy i (by omega) hi)
  let g := fun n : ℕ => 1024*Y n + T*u*n
  have hp : g i - g 0 ≤ ∑ n ∈ range 1023, max (T*u-1024*(Y n-Y (n+1))) 0 := by
    rw [← sum_range_sub g]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega : i ≤ 1023)) (fun n _ _ => le_max_right _ _))
    apply sum_le_sum
    intro n _
    apply le_trans _ (le_max_left _ _)
    unfold g
    push_cast
    exact le_of_eq (by ring)
  simp only [g,h0,Nat.cast_zero] at hp
  unfold envelope
  linarith [mul_le_mul_of_nonneg_left hi1 (mul_nonneg ht.le hu)]

def Grid := ∀ j : ℕ, j < 1024 → GridCell j

theorem grid_envelope (grid : Grid) {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
    ∃ (T : ℝ) (E : ℝ → ℝ), 0 < T ∧ T ≤ 2 ∧ Continuous E ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ u : ℝ, 0 ≤ u → F k x + T*u*x ≤ E u) ∧
      (∫ u in (0:ℝ)..1, E u) - 127*T/(256*(1+k)) ≤ 870015/1000000 := by
  obtain ⟨j,hj,hl,hr⟩ := mesh_index hk
  have cell := grid j hj
  obtain ⟨T,Y,ht,ht2,h0,hy,hc⟩ := cell
  refine ⟨T,envelope T Y,ht,ht2,envelope_continuous _ _,
    fun x hx u hu => envelope_bound hk hl hr hx hu ht h0 hy, ?_⟩
  rw [envelope_integral ht]
  refine le_trans (sub_le_sub_left ?_ _) hc
  have hk0 := hk.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hr ht.le]


variable {r : ℝ}

theorem supporting_line (grid : Grid) (hr : r ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/2) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ 1/δ ∧ ∀ R L, Tails r R L →
      potential R + B*(moment r R - 127*r*(1-r)/256) ≤
        870015/1000000*h r + (1-870015/1000000)*h δ := by
  obtain ⟨hs,ht,he,hv⟩ := side_facts hr
  have hn := h_nonneg hr
  have hnδ := h_nonneg (show δ ∈ Icc (0:ℝ) 1 from ⟨hd.le,by linarith⟩)
  by_cases small : side r < δ
  · have hm : h (side r) ≤ h δ := by
      unfold h power
      have hh := Real.rpow_le_rpow (show 0 ≤ 4*side r*(1-side r) from
        mul_nonneg (by positivity) (by linarith))
        (show 4*side r*(1-side r) ≤ 4*δ*(1-δ) by
          nlinarith [mul_nonneg (sub_nonneg.mpr small.le) (show 0 ≤ 1-side r-δ by linarith)])
        (by norm_num : (0:ℝ) ≤ 2/3)
      linarith
    refine ⟨0,le_rfl,by positivity,?_⟩
    intro R L p
    linarith [p.no_loss hr]
  have hp : 0 < side r := hd.trans_le (not_lt.mp small)
  have hq : 0 < 1-side r := by linarith
  have hk : side r/(1-side r) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_iff₀ hq).mpr (by linarith)⟩
  obtain ⟨T,E,hT,hT2,hE,hb,hc⟩ := grid_envelope grid hk
  let B := h r*T/side r
  refine ⟨B,by unfold B; positivity,?_,?_⟩
  · unfold B
    rw [div_le_div_iff₀ hp hd]
    have hc1 : h r*T ≤ 1 := by nlinarith [h_le_half hr]
    nlinarith
  intro R L p
  have ha := p.compare hr (B := B) (continuous_const.mul hE : Continuous (fun u => h r*E u)) (by
    intro x hx u hu
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb x hx u hu) hn)
    unfold B
    field_simp
    ring)
  rw [intervalIntegral.integral_const_mul] at ha
  have heq : B*(127*r*(1-r)/256) = h r*(127*T/(256*(1+side r/(1-side r)))) := by
    rw [show 127*r*(1-r)/256 = 127*(side r*(1-side r))/256 by rw [hv]; ring,
      show 1+side r/(1-side r) = 1/(1-side r) by field_simp]
    unfold B
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left hc hn]

theorem spectral_contraction (grid : Grid) (hr : r ∈ Icc (0:ℝ) 1)
    {δ η : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hη : 0 ≤ η)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hm : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128 + η) :
    ∑ i, w i * potential (A i) ≤
      870015/1000000*h r + (1-870015/1000000)*h δ + η/(2*δ) := by
  obtain ⟨B,hB,hBd,hp⟩ := supporting_line grid hr hd hd1
  let C := 870015/1000000*h r + (1-870015/1000000)*h δ
  have he : ∑ i, w i * potential (A i) ≤
      ∑ i, (w i*(C-B*(r*(1-r)/256)) + B/2*(w i*q i)) := by
    apply sum_le_sum
    intro i _
    have hi := hp _ _ (tails i)
    rw [hm i] at hi
    unfold C
    linarith [mul_le_mul_of_nonneg_left hi (hw i)]
  rw [sum_add_distrib,← sum_mul,hs,← mul_sum] at he
  unfold C at he
  linarith [mul_le_mul_of_nonneg_left hq hB, mul_le_mul_of_nonneg_right hBd hη,
    show η/(2*δ) = (1/δ)*η/2 by ring]

theorem sampled_contraction (grid : Grid) (hr : r ∈ Icc (0:ℝ) 1)
    {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/128 + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * sample m (A i) ≤ 870015/1000000*h r + 2/(m:ℝ) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hd1 : 1/(4*(m:ℝ)^2) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have he := spectral_contraction grid hr (by positivity) hd1 (by positivity) w q hw hs A L tails hmom hq
  have hh := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left ((tails i).right_grid hm) (hw i))
  simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul] at hh
  have eq : 1/(4*(m:ℝ)^3) / (2 * (1/(4*(m:ℝ)^2))) = 1/(2*m) := by field_simp; ring
  rw [eq] at he
  rw [show 2/(m:ℝ) = 4*(1/(2*(m:ℝ))) by ring]
  linarith only [hh,he,small_mass h1, show 0 ≤ 1/(2*(m:ℝ)) by positivity]


end EffectiveMackeyGleason.FineMirror
