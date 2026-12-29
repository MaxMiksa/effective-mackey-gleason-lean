import EffectiveMackeyGleason.SpectralLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

open MeasureTheory Set intervalIntegral Finset
noncomputable section
namespace EffectiveMackeyGleason.Mirror

def power (x : ℝ) := x ^ (2/3 : ℝ)
def h (r : ℝ) := power (4*r*(1-r)) / 2
def F (k x : ℝ) :=
  (power ((1+x)*(1-k*x)) + power ((1-x)*(1+k*x))) / 2
def upper (j : ℕ) (x : ℝ) :=
  (power ((1+x)*(1-j/512*x)) + power ((1-x)*(1+((j : ℝ)+1)/512*x))) / 2
def J (T w : ℝ) :=
  if T ≤ w then 0 else if 0 ≤ w then (T-w)^2/(2*T) else T/2-w
def cost (T : ℝ) (Y : ℕ → ℝ) :=
  1 + T/1024 + (∑ i ∈ range 511, J T (512*(Y i - Y (i+1))))/512
def GridCell (j : ℕ) : Prop :=
  ∃ (T : ℝ) (Y : ℕ → ℝ), 0 < T ∧ T ≤ 2 ∧ Y 0 = 1 ∧
    (∀ i : ℕ, 0 < i → i < 512 → upper j (i / (512 : ℝ)) ≤ Y i) ∧
    cost T Y - 61*T*512/(124*(512 + (j : ℝ) + 1)) ≤ 87301/100000

theorem power_cube {x : ℝ} (hx : 0 ≤ x) : power x ^ 3 = x ^ 2 := by
  unfold power
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem power_le_of_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : x^2 ≤ y^3) : power x ≤ y := by
  apply (pow_le_pow_iff_left₀ (by unfold power; positivity) hy (by decide : 3 ≠ 0)).mp
  rwa [power_cube hx]

theorem power_mix {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    a * power u + b * power v ≤ power (a*u+b*v) := by
  have inv : ∀ t : ℝ, 0 ≤ t → power t ^ (3/2 : ℝ) = t := by
    intro t ht
    unfold power
    rw [← Real.rpow_mul ht]
    norm_num
  have p := Real.rpow_arith_mean_le_arith_mean_rpow (univ : Finset (Fin 2))
    ![a,b] ![power u,power v] (by intro i _; fin_cases i <;> simp [ha,hb])
    (by simp [Fin.sum_univ_two,hs])
    (by intro i _; fin_cases i <;> simp [power] <;> positivity)
    (by norm_num : (1:ℝ) ≤ 3/2)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv u hu, inv v hv] at p
  have hn : 0 ≤ a * power u + b * power v := by unfold power; positivity
  have q := Real.rpow_le_rpow (Real.rpow_nonneg hn _) p (by norm_num : (0:ℝ) ≤ 2/3)
  rw [← Real.rpow_mul hn, show (3/2:ℝ)*(2/3) = 1 by norm_num, Real.rpow_one] at q
  exact q

theorem F_antitone {k x y : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : F k y ≤ F k x := by
  obtain ⟨hk0,hk1⟩ := hk
  have hy0 := hx.trans hxy
  rcases hy0.eq_or_lt with e | hp
  · have : x = y := by linarith
    rw [this]
  let a := (y+x)/(2*y)
  let b := (y-x)/(2*y)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hs : a+b = 1 := by unfold a b; field_simp; ring
  have hd : (a-b)*y = x := by unfold a b; field_simp; ring
  have hu : 0 ≤ (1+y)*(1-k*y) := mul_nonneg (by linarith) (by nlinarith)
  have hv : 0 ≤ (1-y)*(1+k*y) := mul_nonneg (by linarith) (by positivity)
  have hz : 0 ≤ k*(y^2-x^2) := mul_nonneg hk0 (by nlinarith)
  have p := (power_mix hu hv ha hb hs).trans
    (show power _ ≤ power ((1+x)*(1-k*x)) from
      Real.rpow_le_rpow (by positivity) (by
        linear_combination (1-k*y^2)*hs + (1-k)*hd + hz) (by norm_num))
  have q := (power_mix hv hu ha hb hs).trans
    (show power _ ≤ power ((1-x)*(1+k*x)) from
      Real.rpow_le_rpow (by positivity) (by
        linear_combination (1-k*y^2)*hs - (1-k)*hd + hz) (by norm_num))
  unfold F
  linarith [congrArg (fun t => t*(power ((1+y)*(1-k*y))+power ((1-y)*(1+k*y)))) hs]

theorem affine (T w a b : ℝ) :
    (∫ u in a..b, T*u-w) = T*((b^2-a^2)/2) - (b-a)*w := by
  rw [integral_sub ((by fun_prop : Continuous (fun u : ℝ => T*u)).intervalIntegrable a b)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]

theorem integral_J {T : ℝ} (hT : 0 < T) (w : ℝ) :
    (∫ u in (0:ℝ)..1, max (T*u-w) 0) = J T w := by
  have low : ∀ c : ℝ, 0 ≤ c → T*c ≤ w → (∫ u in (0:ℝ)..c, max (T*u-w) 0) = 0 := by
    intro c hc he
    rw [integral_congr (g := fun _ => (0:ℝ)) (by
      rw [uIcc_of_le hc]
      intro u hu
      exact max_eq_right (by nlinarith [hu.2]))]
    simp
  have high : ∀ c : ℝ, c ≤ 1 → w ≤ T*c →
      (∫ u in c..1, max (T*u-w) 0) = T*((1^2-c^2)/2) - (1-c)*w := by
    intro c hc he
    rw [← affine]
    apply integral_congr
    rw [uIcc_of_le hc]
    intro u hu
    exact max_eq_left (by nlinarith [hu.1])
  unfold J
  split_ifs with hw hw0
  · exact low 1 (by norm_num) (by linarith)
  · have he : T*(w/T) = w := by field_simp
    have hi : ∀ a b, IntervalIntegrable (fun u => max (T*u-w) 0) volume a b :=
      fun a b => (by fun_prop : Continuous (fun u : ℝ => max (T*u-w) 0)).intervalIntegrable a b
    rw [← integral_add_adjacent_intervals (hi 0 (w/T)) (hi _ 1),
      low _ (by positivity) he.le, high _ ((div_le_iff₀ hT).mpr (by linarith)) he.ge]
    field_simp
    ring
  · rw [high 0 (by norm_num) (by linarith)]
    ring

def envelope (T : ℝ) (Y : ℕ → ℝ) (u : ℝ) :=
  1 + T*u/512 + (∑ i ∈ range 511, max (T*u - 512*(Y i - Y (i+1))) 0)/512

theorem envelope_continuous (T : ℝ) (Y : ℕ → ℝ) : Continuous (envelope T Y) := by
  exact Continuous.add (by fun_prop : Continuous (fun u : ℝ => 1 + T*u/512))
    ((continuous_finset_sum _ (fun i _ => (by fun_prop : Continuous
      (fun u : ℝ => max (T*u - 512*(Y i - Y (i+1))) 0)))).div_const _)

theorem envelope_integral {T : ℝ} (hT : 0 < T) (Y : ℕ → ℝ) :
    (∫ u in (0:ℝ)..1, envelope T Y u) = cost T Y := by
  let f := fun (i : ℕ) (u : ℝ) => max (T*u - 512*(Y i - Y (i+1))) 0
  have hi : ∀ i ∈ range 511, IntervalIntegrable (f i) volume 0 1 :=
    fun i _ => (by unfold f; fun_prop : Continuous (f i)).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun u => (∑ i ∈ range 511, f i u)/512) volume 0 1 :=
    ((continuous_finset_sum _ (fun i _ => (by unfold f; fun_prop : Continuous (f i)))).div_const _).intervalIntegrable _ _
  have ht := (by fun_prop : Continuous (fun u : ℝ => T*u/512)).intervalIntegrable (μ := volume) 0 1
  unfold envelope cost
  rw [integral_add (intervalIntegrable_const.add ht) hs, integral_add intervalIntegrable_const ht,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_div, integral_finset_sum hi]
  simp only [f, integral_J hT]
  ring

theorem mesh_index {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : ℕ, i < 512 ∧ (i:ℝ)/512 ≤ x ∧ x ≤ ((i:ℝ)+1)/512 := by
  obtain ⟨h0,h1⟩ := hx
  rcases h1.eq_or_lt with e | hl
  · exact ⟨511, by decide, by rw [e]; norm_num, by rw [e]; norm_num⟩
  refine ⟨⌊512*x⌋₊, ?_, ?_, ?_⟩
  · exact Nat.floor_lt (by positivity) |>.mpr (by norm_num; linarith)
  · linarith [Nat.floor_le (show 0 ≤ 512*x by positivity)]
  · linarith [Nat.lt_floor_add_one (512*x)]

theorem F_le_upper {j : ℕ} {k x : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (hl : (j:ℝ)/512 ≤ k) (hr : k ≤ ((j:ℝ)+1)/512) (hx : x ∈ Icc (0:ℝ) 1) :
    F k x ≤ upper j x := by
  obtain ⟨h0,h1⟩ := hx
  obtain ⟨hk0,hk1⟩ := hk
  unfold F upper power
  gcongr
  · exact mul_nonneg (by linarith) (by nlinarith)
  · exact mul_nonneg (by linarith) (by positivity)
  · linarith

theorem envelope_bound {j : ℕ} {k x u T : ℝ} {Y : ℕ → ℝ}
    (hk : k ∈ Icc (0:ℝ) 1) (hl : (j:ℝ)/512 ≤ k) (hr : k ≤ ((j:ℝ)+1)/512)
    (hx : x ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) (ht : 0 < T) (h0 : Y 0 = 1)
    (hy : ∀ i : ℕ, 0 < i → i < 512 → upper j (i / (512 : ℝ)) ≤ Y i) :
    F k x + T*u*x ≤ envelope T Y u := by
  obtain ⟨i,hi,hi0,hi1⟩ := mesh_index hx
  have hf : F k x ≤ Y i := by
    apply (F_antitone hk (by positivity) hi0 hx.2).trans
    by_cases e : i = 0
    · simp [e,F,power,h0]
    exact (F_le_upper hk hl hr ⟨by positivity,hi0.trans hx.2⟩).trans (hy i (by omega) hi)
  let g := fun n : ℕ => 512*Y n + T*u*n
  have hp : g i - g 0 ≤ ∑ n ∈ range 511, max (T*u-512*(Y n-Y (n+1))) 0 := by
    rw [← sum_range_sub g]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega : i ≤ 511)) (fun n _ _ => le_max_right _ _))
    apply sum_le_sum
    intro n _
    apply le_trans _ (le_max_left _ _)
    unfold g
    push_cast
    exact le_of_eq (by ring)
  simp only [g,h0,Nat.cast_zero] at hp
  unfold envelope
  linarith [mul_le_mul_of_nonneg_left hi1 (mul_nonneg ht.le hu)]

def Grid := ∀ j : ℕ, j ≤ 256 → GridCell j ∧ GridCell (511-j)

theorem grid_envelope (grid : Grid) {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
    ∃ (T : ℝ) (E : ℝ → ℝ), 0 < T ∧ T ≤ 2 ∧ Continuous E ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ u : ℝ, 0 ≤ u → F k x + T*u*x ≤ E u) ∧
      (∫ u in (0:ℝ)..1, E u) - 61*T/(124*(1+k)) ≤ 87301/100000 := by
  obtain ⟨j,hj,hl,hr⟩ := mesh_index hk
  have cell : GridCell j := by
    by_cases he : j ≤ 256
    · exact (grid j he).1
    have hp := (grid (511-j) (by omega)).2
    rwa [show 511-(511-j) = j by omega] at hp
  obtain ⟨T,Y,ht,ht2,h0,hy,hc⟩ := cell
  refine ⟨T,envelope T Y,ht,ht2,envelope_continuous _ _,
    fun x hx u hu => envelope_bound hk hl hr hx hu ht h0 hy, ?_⟩
  rw [envelope_integral ht]
  refine le_trans (sub_le_sub_left ?_ _) hc
  have hk0 := hk.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hr ht.le]

theorem h_compl (r : ℝ) : h (1-r) = h r := by
  unfold h
  rw [show 4*(1-r)*(1-(1-r)) = 4*r*(1-r) by ring]

theorem h_nonneg {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : 0 ≤ h r := by
  obtain ⟨h0,h1⟩ := hr
  have := sub_nonneg.mpr h1
  unfold h power
  positivity

theorem h_le_half {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : h r ≤ 1/2 := by
  obtain ⟨h0,h1⟩ := hr
  unfold h power
  have p := Real.rpow_le_rpow (show 0 ≤ 4*r*(1-r) from
    mul_nonneg (by positivity) (by linarith)) (show 4*r*(1-r) ≤ 1 by
      nlinarith [sq_nonneg (2*r-1)]) (by norm_num : (0:ℝ) ≤ 2/3)
  rw [Real.one_rpow] at p
  linarith

theorem h_pair {r x : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/2) (hx : x ∈ Icc (0:ℝ) 1) :
    (h (r+r*x) + h (r-r*x))/2 = h r * F (r/(1-r)) x := by
  obtain ⟨hx0,hx1⟩ := hx
  have hd : 0 < 1-r := by linarith
  have hk : r/(1-r) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hn : 0 ≤ 4*r*(1-r) := by positivity
  have ha : 0 ≤ (1+x)*(1-r/(1-r)*x) :=
    mul_nonneg (by linarith) (by nlinarith [div_nonneg hr.le hd.le])
  have hb : 0 ≤ (1-x)*(1+r/(1-r)*x) := mul_nonneg (by linarith) (by positivity)
  unfold h F power
  rw [show 4*(r+r*x)*(1-(r+r*x)) = 4*r*(1-r)*((1+x)*(1-r/(1-r)*x)) by
        field_simp; ring,
      show 4*(r-r*x)*(1-(r-r*x)) = 4*r*(1-r)*((1-x)*(1+r/(1-r)*x)) by
        field_simp; ring, Real.mul_rpow hn ha, Real.mul_rpow hn hb]
  ring

def side (r : ℝ) := min r (1-r)

theorem side_facts {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ side r ∧ side r ≤ 1/2 ∧ h (side r) = h r ∧
      side r * (1-side r) = r*(1-r) := by
  unfold side
  obtain ⟨h0,h1⟩ := hr
  rcases le_total r (1-r) with p | p
  · rw [min_eq_left p]
    exact ⟨h0,by linarith,rfl,rfl⟩
  rw [min_eq_right p]
  exact ⟨by linarith,by linarith,h_compl _,by ring⟩

theorem same_threshold {r a b : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ha : a ≤ 1) (hb : 0 ≤ b) (hab : b ≤ a) (hm : a+b = 2*r) :
    ∃ x ∈ Icc (0:ℝ) 1, a-r = side r*x ∧
      (h a + h b)/2 = h r * F (side r/(1-side r)) x := by
  have hp : 0 ≤ a-r := by linarith
  have hq : a-r ≤ side r := le_min (by linarith) (by linarith)
  obtain ⟨hs,ht,he,_⟩ := side_facts hr
  rcases hs.eq_or_lt with ez | hz
  · have ea : a = r := by linarith
    have eb : b = r := by linarith
    refine ⟨0,⟨le_rfl,zero_le_one⟩,by ring_nf; linarith,?_⟩
    simp [ea,eb,F,power]
  let x := (a-r)/side r
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hp hz.le,(div_le_iff₀ hz).mpr (by linarith)⟩
  have hd : a-r = side r*x := by unfold x; field_simp
  refine ⟨x,hx,hd,?_⟩
  have p := h_pair hz ht hx
  rw [he] at p
  rcases le_total r (1-r) with l | l
  · have e : side r = r := min_eq_left l
    rwa [show side r+side r*x = a by linarith, show side r-side r*x = b by linarith] at p
  have e : side r = 1-r := min_eq_right l
  rw [show side r+side r*x = 1-b by linarith, show side r-side r*x = 1-a by linarith,
    h_compl, h_compl, add_comm] at p
  exact p

def lo (u : ℝ) := 1/2 - 1/2*u
def hi (u : ℝ) := 1/2*u + 1/2

theorem fold_integral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun u => (f (lo u)+f (hi u))/2) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, (f (lo u)+f (hi u))/2) = ∫ t in (0:ℝ)..1, f t := by
  have hl : IntervalIntegrable f volume 0 (1/2) :=
    hf.mono_set (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2),Set.uIcc_of_le zero_le_one]
                    exact Icc_subset_Icc le_rfl (by norm_num))
  have hh : IntervalIntegrable f volume (1/2) 1 :=
    hf.mono_set (by rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1),Set.uIcc_of_le zero_le_one]
                    exact Icc_subset_Icc (by norm_num) le_rfl)
  have l := ((hl.comp_sub_left (1/2)).symm.comp_mul_left (1/2))
  have g := (hh.comp_add_right (1/2)).comp_mul_left (1/2)
  norm_num at l g
  unfold lo hi
  refine ⟨(l.add g).div_const _,?_⟩
  rw [intervalIntegral.integral_div, integral_add l g,
    integral_comp_sub_mul f (by norm_num : (1:ℝ)/2 ≠ 0) (1/2),
    integral_comp_mul_add f (by norm_num : (1:ℝ)/2 ≠ 0) (1/2),
    ← integral_add_adjacent_intervals hl hh]
  norm_num [smul_eq_mul]
  ring

/-- The two tails use closed and open cuts respectively. -/
structure Tails (r : ℝ) (R L : ℝ → ℝ) : Prop where
  range : ∀ t ∈ Icc (0:ℝ) 1, R t ∈ Icc (0:ℝ) 1
  inclusion : ∀ t ∈ Ioo (0:ℝ) 1, L t ≤ R t
  order : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, t < s → R s ≤ L t
  reflection : ∀ t ∈ Ioo (0:ℝ) 1, R t + L (1-t) = 2*r
  decreasing : AntitoneOn R (Icc (0:ℝ) 1)

variable {r : ℝ} {R L : ℝ → ℝ}

theorem Tails.exceptions (p : Tails r R L) :
    {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ L t < R t}.Countable := by
  let s := {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ L t < R t}
  have ex : ∀ t : s, ∃ q : ℚ, L t < q ∧ (q:ℝ) < R t := fun t => exists_rat_btwn t.property.2
  choose q hq using ex
  have inj : Function.Injective q := by
    intro a b he
    have h := hq a
    rw [he] at h
    apply Subtype.ext
    rcases lt_trichotomy a.val b.val with l | l | l
    · linarith [p.order _ a.property.1 _ b.property.1 l, (hq b).2]
    · exact l
    · linarith [p.order _ b.property.1 _ a.property.1 l, (hq b).1]
  exact Set.countable_coe_iff.mp (Function.Injective.countable inj)

theorem Tails.mirror (p : Tails r R L) :
    ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) 1), R (lo u) + R (hi u) = 2*r := by
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  have inj : Function.Injective hi := by intro a b e; unfold hi at e; linarith
  refine measure_mono_null ?_ (((p.exceptions.preimage inj).insert 1).measure_zero volume)
  intro u hu
  change ¬ (u ∈ Ioc (0:ℝ) 1 → R (lo u) + R (hi u) = 2*r) at hu
  push_neg at hu
  rcases hu with ⟨⟨hu0,hu1⟩,hne⟩
  rcases hu1.eq_or_lt with e | e
  · exact Or.inl e
  have ha : lo u ∈ Ioo (0:ℝ) 1 := by unfold lo; constructor <;> linarith
  have hb : hi u ∈ Ioo (0:ℝ) 1 := by unfold hi; constructor <;> linarith
  have he := p.reflection _ ha
  rw [show 1-lo u = hi u by unfold hi lo; ring] at he
  exact Or.inr ⟨hb,(p.inclusion _ hb).lt_of_ne (by intro eq; rw [eq] at he; contradiction)⟩

theorem Tails.integrable (p : Tails r R L) :
    IntervalIntegrable R volume 0 1 ∧ IntervalIntegrable (fun t => h (R t)) volume 0 1 := by
  have hR : IntervalIntegrable R volume 0 1 :=
    AntitoneOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; exact p.decreasing)
  refine ⟨hR, (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_⟩
  have hc : Continuous h := by unfold h power; fun_prop (disch := norm_num)
  refine (intervalIntegrable_const : IntervalIntegrable (fun _ => (1:ℝ)/2) volume 0 1).1.mono' (hc.comp_aestronglyMeasurable hR.1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hp := p.range t ⟨ht.1.le,ht.2⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (h_nonneg hp)]
  exact h_le_half hp

def moment (r : ℝ) (R : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, (R t-r)*(1-2*t)
def potential (R : ℝ → ℝ) := ∫ t in (0:ℝ)..1, h (R t)

theorem Tails.compare (p : Tails r R L) (hr : r ∈ Icc (0:ℝ) 1)
    {B : ℝ} {E : ℝ → ℝ} (hc : Continuous E)
    (bound : ∀ x ∈ Icc (0:ℝ) 1, ∀ u : ℝ, 0 ≤ u →
      h r * F (side r/(1-side r)) x + B * (side r*x*u) ≤ E u) :
    potential R + B * moment r R ≤ ∫ u in (0:ℝ)..1, E u := by
  let f := fun t => h (R t) + B*((R t-r)*(1-2*t))
  obtain ⟨hR,hH⟩ := p.integrable
  have hM : IntervalIntegrable (fun t => (R t-r)*(1-2*t)) volume 0 1 :=
    (hR.sub intervalIntegrable_const).mul_continuousOn (by fun_prop)
  have hf : IntervalIntegrable f volume 0 1 := hH.add (hM.const_mul B)
  have he : potential R + B * moment r R = ∫ t in (0:ℝ)..1, f t := by
    unfold f potential moment
    rw [integral_add hH (hM.const_mul B), intervalIntegral.integral_const_mul]
  obtain ⟨hiF,eq⟩ := fold_integral hf
  rw [he,← eq,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.integral_mono_ae hiF.1 (hc.intervalIntegrable 0 1).1
  filter_upwards [p.mirror,ae_restrict_mem measurableSet_Ioc] with u hm hu
  obtain ⟨hu0,hu1⟩ := hu
  have hl : lo u ∈ Icc (0:ℝ) 1 := by unfold lo; constructor <;> linarith
  have hh : hi u ∈ Icc (0:ℝ) 1 := by unfold hi; constructor <;> linarith
  have hab := p.decreasing hl hh (by unfold lo hi; linarith)
  obtain ⟨x,hx,hx1,hx2⟩ := same_threshold hr (p.range _ hl).2 (p.range _ hh).1 hab hm
  have hle := bound x hx u hu0.le
  rw [← hx2,← hx1] at hle
  change (f (lo u) + f (hi u))/2 ≤ E u
  unfold f
  rw [show 1-2*lo u = u by unfold lo; ring, show 1-2*hi u = -u by unfold hi; ring]
  linarith [congrArg (fun z => B*z*u) hm]

theorem Tails.no_loss (p : Tails r R L) (hr : r ∈ Icc (0:ℝ) 1) :
    potential R ≤ h r := by
  obtain ⟨hs,ht,_,_⟩ := side_facts hr
  have hd : 0 < 1-side r := by linarith
  have hk : side r/(1-side r) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_iff₀ hd).mpr (by linarith)⟩
  have he := p.compare hr (B := 0) (continuous_const (y := h r)) (by
    intro x hx u _
    have hf := F_antitone hk (le_refl 0) hx.1 hx.2
    have hz : F (side r/(1-side r)) 0 = 1 := by simp [F,power]
    rw [hz] at hf
    linarith [mul_le_mul_of_nonneg_left hf (h_nonneg hr)])
  simpa using he

theorem supporting_line (grid : Grid) (hr : r ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/2) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ 1/δ ∧ ∀ R L, Tails r R L →
      potential R + B*(moment r R - 61*r*(1-r)/124) ≤
        87301/100000*h r + (1-87301/100000)*h δ := by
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
  have heq : B*(61*r*(1-r)/124) = h r*(61*T/(124*(1+side r/(1-side r)))) := by
    rw [show 61*r*(1-r)/124 = 61*(side r*(1-side r))/124 by rw [hv]; ring,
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
    (hq : ∑ i, w i*q i ≤ r*(1-r)/62 + η) :
    ∑ i, w i * potential (A i) ≤
      87301/100000*h r + (1-87301/100000)*h δ + η/(2*δ) := by
  obtain ⟨B,hB,hBd,hp⟩ := supporting_line grid hr hd hd1
  let C := 87301/100000*h r + (1-87301/100000)*h δ
  have he : ∑ i, w i * potential (A i) ≤
      ∑ i, (w i*(C-B*(r*(1-r)/124)) + B/2*(w i*q i)) := by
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

section Algebra
variable {A : Type*} [Ring A]

theorem anticommutation {p q : A} (hp : p*p=p) (hq : q*q=q) :
    (p+q-1)*(p-q) = -(p-q)*(p+q-1) ∧ (p+q-1)^2+(p-q)^2 = 1 := by
  constructor <;> simp only [sq, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
    neg_mul, hp, hq] <;> abel

theorem unitary_reflection {p s : A} (hp : p*p=p) (hs : s*s=1) :
    (s*p*s)*(s*p*s) = s*p*s := by
  calc
    _ = s*(p*(s*s)*p)*s := by noncomm_ring
    _ = _ := by rw [hs,mul_one,hp]

theorem flip_on_support {a b v : A} (hab : a*b = -(b*a)) (hv : v*b=b*v)
    (ha : v*a=a*v) : a*(b*v) = -((b*v)*a) ∧ (b*v)^2 = b^2*v^2 := by
  constructor
  · rw [← mul_assoc,hab,neg_mul,mul_assoc,← ha,mul_assoc]
  · simp only [sq]
    rw [mul_assoc,← mul_assoc v,hv]
    noncomm_ring

end Algebra

def rise (x : ℝ) := h (min (1-x) (1/2))

theorem h_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) : h a ≤ h b := by
  unfold h power
  have h0 : 0 ≤ 4*a*(1-a) := mul_nonneg (by positivity) (by linarith)
  have h1 : 4*a*(1-a) ≤ 4*b*(1-b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1-b-a by linarith)]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow h0 h1 (by norm_num)) (by norm_num)

theorem rise_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    rise b ≤ rise a ∧ h a - h b ≤ rise a - rise b := by
  unfold rise
  constructor
  · exact h_mono (le_min (by linarith) (by norm_num))
      (min_le_min_right _ (by linarith)) (min_le_right _ _)
  rcases le_total (1-a) (1/2) with l | l
  · rw [min_eq_left l, min_eq_left (show 1-b ≤ 1/2 by linarith), h_compl,h_compl]
  rw [min_eq_right l]
  rcases le_total (1-b) (1/2) with q | q
  · rw [min_eq_left q,h_compl]
    linarith [h_mono ha (show a ≤ 1/2 by linarith) le_rfl]
  rw [min_eq_right q]
  linarith [h_mono ha hab (by linarith)]

def sample (m : ℕ) (R : ℝ → ℝ) :=
  (∑ i ∈ range m, h (R (((i:ℝ)+1)/m)))/(m:ℝ)

theorem Tails.right_grid (p : Tails r R L) {m : ℕ} (hm : 0 < m) :
    sample m R ≤ potential R + 1/(2*(m:ℝ)) := by
  let t := fun i : ℕ => (i:ℝ)/m
  let g := fun i => rise (R (t i))
  let f := fun x => h (R x)
  have mh : (0:ℝ) < m := by positivity
  have tz : t 0 = 0 := by simp [t]
  have tm : t m = 1 := div_self mh.ne'
  have mt : Monotone t := fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) mh.le
  have hi : ∀ i < m, IntervalIntegrable f volume (t i) (t (i+1)) := by
    intro i him
    apply p.integrable.2.mono_set
    rw [Set.uIcc_of_le (mt (Nat.le_succ i)), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (tz.ge.trans (mt (Nat.zero_le i))) ((mt him).trans tm.le)
  have he : ∀ i < m, f (t (i+1))/m ≤
      (∫ x in t i..t (i+1), f x) + (g (i+1)-g i)/m := by
    intro i him
    have hlo : 0 ≤ t i := tz.ge.trans (mt (Nat.zero_le i))
    have hhi : t (i+1) ≤ 1 := (mt him).trans tm.le
    have hab := mt (Nat.le_succ i)
    let C := f (t (i+1)) - (g (i+1)-g i)
    have hle : (∫ _ in t i..t (i+1), C) ≤ ∫ x in t i..t (i+1), f x := by
      apply integral_mono_on hab intervalIntegrable_const (hi i him)
      intro x hx
      have ha : t i ∈ Icc (0:ℝ) 1 := ⟨hlo,hab.trans hhi⟩
      have hb : t (i+1) ∈ Icc (0:ℝ) 1 := ⟨hlo.trans hab,hhi⟩
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hlo.trans hx.1,hx.2.trans hhi⟩
      have q := (rise_diff (p.range _ hb).1 (p.decreasing hx' hb hx.2) (p.range _ hx').2).2
      have s := (rise_diff (p.range _ hx').1 (p.decreasing ha hx' hx.1) (p.range _ ha).2).1
      unfold C g f
      linarith
    rw [intervalIntegral.integral_const,smul_eq_mul,
      show t (i+1)-t i = 1/m by unfold t; push_cast; ring] at hle
    unfold C at hle
    rw [← sub_le_iff_le_add,← sub_div,div_eq_mul_one_div,mul_comm]
    exact hle
  have hsum := sum_le_sum (s := Finset.range m) (fun i hi' => he i (mem_range.mp hi'))
  rw [← sum_div,sum_add_distrib,sum_integral_adjacent_intervals hi,← sum_div,
    sum_range_sub g,tz,tm] at hsum
  have hg : ∀ i, i ≤ m → g i ∈ Icc (0:ℝ) (1/2) := by
    intro i him
    have hr' := p.range (t i) ⟨tz.ge.trans (mt (Nat.zero_le i)),(mt him).trans tm.le⟩
    have hs : min (1-R (t i)) (1/2) ∈ Icc (0:ℝ) 1 :=
      ⟨le_min (sub_nonneg.mpr hr'.2) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
    exact ⟨h_nonneg hs,h_le_half hs⟩
  unfold sample potential
  simp only [f,t,Nat.cast_add,Nat.cast_one] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  linarith [div_le_div_of_nonneg_right (show g m - g 0 ≤ 1/2 by
    linarith [(hg m le_rfl).2,(hg 0 (Nat.zero_le m)).1]) mh.le,
    show (1/2:ℝ)/m = 1/(2*m) by ring]

theorem small_mass {m : ℝ} (hm : 1 ≤ m) :
    h (1/(4*m^2)) ≤ 1/(2*m) := by
  have hm0 : 0 < m := by linarith
  let δ := 1/(4*m^2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := by unfold δ; rw [div_le_iff₀ (by positivity)]; nlinarith
  have he : power (4*δ*(1-δ)) ≤ 1/m := by
    have hz : 0 ≤ 4*δ*(1-δ) := mul_nonneg (by positivity) (by linarith)
    apply power_le_of_cube hz (by positivity)
    calc
      _ ≤ (4*δ)^2 := by exact pow_le_pow_left₀ hz (by nlinarith [sq_nonneg δ]) 2
      _ = 1/m^4 := by unfold δ; field_simp; ring
      _ ≤ (1/m)^3 := by rw [div_pow,one_pow]; gcongr <;> first | exact hm | decide
  change power (4*δ*(1-δ))/2 ≤ _
  exact (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem sampled_contraction (grid : Grid) (hr : r ∈ Icc (0:ℝ) 1)
    {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A L : ι → ℝ → ℝ) (tails : ∀ i, Tails r (A i) (L i))
    (hmom : ∀ i, moment r (A i) = (r*(1-r)-q i)/2)
    (hq : ∑ i, w i*q i ≤ r*(1-r)/62 + 1/(4*(m:ℝ)^3)) :
    ∑ i, w i * sample m (A i) ≤ 87301/100000*h r + 2/(m:ℝ) := by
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

theorem Tails.mean (p : Tails r R L) : (∫ t in (0:ℝ)..1, R t) = r := by
  rw [← (fold_integral p.integrable.1).2]
  calc
    _ = ∫ _ in (0:ℝ)..1, r := by
      apply intervalIntegral.integral_congr_ae
      rw [Set.uIoc_of_le zero_le_one]
      apply (ae_restrict_iff' measurableSet_Ioc).mp
      filter_upwards [p.mirror] with u hu
      linarith
    _ = _ := by simp

theorem Tails.moment_eq (p : Tails r R L) :
    moment r R = r - ∫ t in (0:ℝ)..1, R t*(2*t) := by
  have hR := p.integrable.1
  have ht : IntervalIntegrable (fun t => R t*(2*t)) volume 0 1 :=
    hR.mul_continuousOn (by fun_prop)
  have hl : IntervalIntegrable (fun t : ℝ => 2*r*t-r) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => 2*r*t-r)).intervalIntegrable _ _
  unfold moment
  rw [show (fun t => (R t-r)*(1-2*t)) = (fun t => R t - R t*(2*t) + (2*r*t-r)) by
    funext t; ring,integral_add (hR.sub ht) hl, integral_sub hR ht, p.mean,affine]
  ring

section Trace
variable {A : Type*} [Ring A] (τ : A →+ ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
include cyc

theorem trace_defect {p e : A} (hp : p*p=p) (he : e*e=e) :
    τ (p*(1-(e+e))*p*(1-(e+e))) = τ p - 4*τ (e*p*(1-e)*p*e) := by
  have h₁ : τ (p*e*p) = τ (p*e) := by rw [cyc (p*e) p,← mul_assoc,hp]
  have h₂ : τ (e*p*e) = τ (p*e) := by rw [cyc (e*p) e,← mul_assoc,he,cyc]
  have h₃ : τ (e*p*e*p*e) = τ (p*e*p*e) := by
    rw [cyc (e*p*e*p) e,← mul_assoc,← mul_assoc,← mul_assoc,he]
    rw [cyc (p*e*p) e]
    simp only [mul_assoc]
  rw [show e*p*(1-e)*p*e = e*p*e - e*p*e*p*e by
    rw [mul_sub,mul_one,sub_mul,sub_mul,mul_assoc e p p,hp],map_sub,h₂,h₃]
  simp only [mul_sub,mul_add,sub_mul,add_mul,mul_one,hp,map_add,map_sub,h₁]
  ring

theorem centered_trace {p s z : A} (hs : s*s=1) (hz : z*s=s*z)
    (hpz : τ (p*z) = r^2) (hzz : τ (z*z) = r^2) :
    τ ((p-z)*s*(p-z)*s) = τ (p*s*p*s) - r^2 := by
  have he : p*s*z*s = p*z := by rw [mul_assoc p s z,← hz,← mul_assoc,mul_assoc,hs,mul_one]
  have hf : z*s*z*s = z*z := by rw [mul_assoc z s z,← hz,← mul_assoc,mul_assoc,hs,mul_one]
  have hg : τ (z*s*p*s) = τ (p*z) := by
    rw [mul_assoc (z*s) p s,cyc,← mul_assoc,he]
  simp only [sub_mul,mul_sub,map_sub,he,hf,hg,hpz,hzz]
  ring

theorem pinched_second {p s d : A} (hp : p*p=p) (hs : s*s=1) (hd : d+d=p+s*p*s) :
    4*τ (d*d) = 2*τ p + 2*τ (p*s*p*s) := by
  have hq := unitary_reflection hp hs
  have ht : τ (s*p*s) = τ p := by rw [cyc (s*p) s,← mul_assoc,hs,one_mul]
  have he := congrArg τ (congrArg (fun a : A => a*a) hd)
  change τ ((d+d)*(d+d)) = τ ((p+s*p*s)*(p+s*p*s)) at he
  rw [add_mul,add_mul p,mul_add p,mul_add (s*p*s),hp,hq] at he
  simp only [mul_add,map_add,ht,cyc (s*p*s) p,← mul_assoc] at he
  linarith

end Trace

section Spectral
variable {A : Type*} [Ring A] (τ : A →+ ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
include cyc

theorem operator_moment (p : Tails r R L) {P s z d : A} (hp : P*P=P)
    (hs : s*s=1) (hd : d+d=P+s*P*s) (hz : z*s=s*z)
    (hpz : τ (P*z) = r^2) (hzz : τ (z*z) = r^2) (hr : τ P = r)
    (layer : (∫ t in (0:ℝ)..1, R t*(2*t)) = τ (d*d)) :
    moment r R = (r*(1-r)-τ ((P-z)*s*(P-z)*s))/2 := by
  rw [p.moment_eq,layer,centered_trace τ cyc hs hz hpz hzz]
  linarith [pinched_second τ cyc hp hs hd]

theorem reflected_trace {v b d : A} (hv : v*v=b) (hb : b*d=d) :
    τ (v*d*v) = τ d := by
  rw [cyc (v*d) v,← mul_assoc,hv,hb]

/-- The fixed summand is a projection. On the other summand the sign
    carries a closed upper cut to the complement of the open upper cut. -/
theorem spectral_tails {v b d fixed : A} (C O : ℝ → A)
    (hv : v*v=b) (hb : b*d=d) (hd : v*d*v=b-d)
    (hc : ∀ t ∈ Ioo (0:ℝ) 1, b*C t=C t)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, v*C t*v=b-O (1-t))
    (hr : r = τ fixed + τ d)
    (closed : ∀ t ∈ Ioo (0:ℝ) 1, R t = τ fixed + τ (C t))
    (opened : ∀ t ∈ Ioo (0:ℝ) 1, L t = τ fixed + τ (O t))
    (bounded : ∀ t ∈ Icc (0:ℝ) 1, R t ∈ Icc (0:ℝ) 1)
    (incl : ∀ t ∈ Ioo (0:ℝ) 1, τ (O t) ≤ τ (C t))
    (order : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, t < s → τ (C s) ≤ τ (O t))
    (atZero : R 0 = 1)
    (atOne : ∀ t ∈ Ioo (0:ℝ) 1, R 1 ≤ R t) : Tails r R L := by
  have inc : ∀ t ∈ Ioo (0:ℝ) 1, L t ≤ R t := by
    intro t ht
    rw [opened t ht,closed t ht]
    exact add_le_add le_rfl (incl t ht)
  have ord : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, t < s → R s ≤ L t := by
    intro t ht s ht' hts
    rw [closed s ht',opened t ht]
    exact add_le_add le_rfl (order t ht s ht' hts)
  refine ⟨bounded,inc,ord,?_,?_⟩
  · intro t ht
    have ht' : 1-t ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    have e := reflected_trace τ cyc hv hb
    have f := reflected_trace τ cyc hv (hc t ht)
    rw [hd,map_sub] at e
    rw [hs t ht,map_sub] at f
    rw [closed t ht,opened _ ht',hr]
    linarith
  intro t ht s ht' hts
  rcases hts.eq_or_lt with e | l
  · rw [e]
  rcases ht.1.eq_or_lt with e | e
  · rw [← e,atZero]
    exact (bounded s ht').2
  have h : t ∈ Ioo (0:ℝ) 1 := ⟨e,l.trans_le ht'.2⟩
  rcases ht'.2.eq_or_lt with f | f
  · rw [f]
    exact atOne t h
  exact (ord t h s ⟨e.trans l,f⟩ l).trans (inc t h)
end Spectral

end EffectiveMackeyGleason.Mirror
