import EffectiveMackeyGleason.Exception

/-! Spectral comparison, fixed plane fits and the exceptional summand. -/

namespace EMG.Jordan

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint approximation of an element and its spectral value by threshold sums.
The cost is one for positive contractions and twice the radius for signed inputs. -/
def Layers (μ : E → ℝ) (P : Set E) (x : E) (v r : ℝ) : Prop :=
  (x, v) ∈ closure {z : E × ℝ | ∃ (n : ℕ) (a : Fin n → ℝ) (p : Fin n → E),
    (∀ i, p i ∈ P) ∧ (∑ i, |a i|) ≤ r ∧
    z = (∑ i, a i • p i, ∑ i, a i * μ (p i))}

def Fits (μ : E → ℝ) (P : Set E) (c : ℝ) (L : E →L[ℝ] ℝ) : Prop :=
  ∀ p ∈ P, |μ p - L p| ≤ c

theorem Layers.compare {μ : E → ℝ} {P : Set E} {x : E} {v r c : ℝ}
    (h : Layers μ P x v r) {L : E →L[ℝ] ℝ} (hf : Fits μ P c L) (hc : 0 ≤ c) :
    |v - L x| ≤ r * c := by
  have closed : IsClosed {z : E × ℝ | |z.2 - L z.1| ≤ r * c} :=
    isClosed_le (continuous_snd.sub (L.continuous.comp continuous_fst)).abs continuous_const
  refine closed.closure_subset_iff.mpr ?_ h
  rintro _ ⟨n, a, p, hp, ha, rfl⟩
  change |(∑ i, a i * μ (p i)) - L (∑ i, a i • p i)| ≤ r * c
  simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hc)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _ (hp i)) (abs_nonneg _)

theorem addError {a b c d r s : ℝ} (h : |a - b| ≤ r) (k : |c - d| ≤ s) :
    |(a + c) - (b + d)| ≤ r + s := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem bridge {a b c r s : ℝ} (h : |a - b| ≤ r) (k : |b - c| ≤ s) :
    |a - c| ≤ r + s := by
  rw [← sub_add_sub_cancel a b c]
  exact (abs_add_le _ _).trans (add_le_add h k)

/-- A model is specified by its projections. The same family supplies both
moving two-direction comparisons and the four fixed complex planes. -/
structure PlaneCover (μ F : E → ℝ) (X : V →L[ℝ] E) (c : ℝ) where
  models : Set (Set E)
  localFit : ∀ P ∈ models, ∃ L, Fits μ P c L
  moving : ∀ x y : V, ∃ P ∈ models, ∀ z ∈ ({x, y, x + y} : Set V),
    Layers μ P (X z) (F (X z)) (2 * ‖z‖)
  plane : Fin 4 → V →L[ℝ] V
  fixed : ∀ i, ∃ P ∈ models, ∀ x : V,
    Layers μ P (X (plane i x)) (F (X (plane i x))) (2 * ‖plane i x‖)
  split : ∀ x, plane 0 x + plane 1 x + (plane 2 x + plane 3 x) = x
  small : ∀ i x, ‖plane i x‖ ≤ ‖x‖
  left : ∀ x, ‖plane 0 x + plane 1 x‖ ≤ ‖x‖
  right : ∀ x, ‖plane 2 x + plane 3 x‖ ≤ ‖x‖

namespace PlaneCover

variable {μ F : E → ℝ} {X : V →L[ℝ] E} {c : ℝ} (A : PlaneCover μ F X c)
include A

theorem defect (hc : 0 ≤ c) (x y : V) :
    |F (X (x + y)) - (F (X x) + F (X y))| ≤
      2 * (‖x + y‖ + ‖x‖ + ‖y‖) * c := by
  obtain ⟨P, hP, hs⟩ := A.moving x y
  obtain ⟨L, hl⟩ := A.localFit P hP
  have h := (hs (x+y) (by simp)).compare hl hc
  have k := addError ((hs x (by simp)).compare hl hc) ((hs y (by simp)).compare hl hc)
  rw [map_add X, map_add L] at h
  rw [map_add X]
  rw [abs_sub_comm] at k
  exact (bridge h k).trans (by ring_nf; exact le_rfl)

theorem quasi (hc : 0 ≤ c) (x y : V) :
    |F (X (x + y)) - (F (X x) + F (X y))| ≤ 4 * c * (‖x‖ + ‖y‖) := by
  exact (A.defect hc x y).trans (by nlinarith [mul_le_mul_of_nonneg_right (norm_add_le x y) hc])

theorem merge (hc : 0 ≤ c) {x y : V} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hs : ‖x+y‖ ≤ r) :
    |F (X (x + y)) - (F (X x) + F (X y))| ≤ 6 * c * r := by
  refine (A.defect hc x y).trans ?_
  rw [show 6 * c * r = 2 * (r + r + r) * c by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs hx) hy) (by norm_num)) hc

theorem fixedFit (hc : 0 ≤ c) :
    ∃ L : V →L[ℝ] ℝ, ∀ x, |F (X x) - L x| ≤ 26 * c * ‖x‖ := by
  have single (i : Fin 4) : ∃ L : V →L[ℝ] ℝ, ∀ x,
      |F (X (A.plane i x)) - L x| ≤ 2 * c * ‖x‖ := by
    obtain ⟨P, hP, hs⟩ := A.fixed i
    obtain ⟨L, hL⟩ := A.localFit P hP
    refine ⟨(L.comp X).comp (A.plane i), fun x => ((hs x).compare hL hc).trans ?_⟩
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (A.small i x) (by positivity)
  choose L hL using single
  refine ⟨L 0 + L 1 + (L 2 + L 3), fun x => ?_⟩
  have l := bridge (A.merge hc (A.small 0 x) (A.small 1 x) (A.left x))
    (addError (hL 0 x) (hL 1 x))
  have r := bridge (A.merge hc (A.small 2 x) (A.small 3 x) (A.right x))
    (addError (hL 2 x) (hL 3 x))
  have root := A.merge hc (A.left x) (A.right x) (by rw [A.split])
  rw [A.split] at root
  simp only [ContinuousLinearMap.add_apply]
  exact (bridge root (addError l r)).trans (by ring_nf; exact le_rfl)

end PlaneCover

/-- Coordinate maps are fixed. Only the real comparison model may vary with p. -/
structure AlbertCover (μ F : E → ℝ) (P : Set E) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] (b c r : ℝ) where
  diag : E →L[ℝ] E
  entry : Fin 3 → E →L[ℝ] V
  slot : Fin 3 → V →L[ℝ] E
  decompose : ∀ p ∈ P, p = diag p + ∑ i, slot i (entry i p)
  half : ∀ p ∈ P, ∀ i, ‖entry i p‖ ≤ 1/2
  planes : ∀ i, PlaneCover μ F (slot i) c
  boolean : ∃ Q L, Fits μ Q b L ∧ ∀ p ∈ P, Layers μ Q (diag p) (F (diag p)) 1
  realModels : Set (Set E)
  realFit : ∀ Q ∈ realModels, ∃ L, Fits μ Q r L
  common : ∀ p ∈ P, ∃ Q ∈ realModels, p ∈ Q ∧
    Layers μ Q (diag p) (F (diag p)) 1 ∧
    ∀ i, Layers μ Q (slot i (entry i p)) (F (slot i (entry i p))) (2 * ‖entry i p‖)

namespace AlbertCover

variable {μ F : E → ℝ} {P : Set E} {b c r : ℝ} (A : AlbertCover μ F P V b c r)

theorem compare (hr : 0 ≤ r) {p : E} (hp : p ∈ P) :
    |μ p - (F (A.diag p) + ∑ i, F (A.slot i (A.entry i p)))| ≤ 5 * r := by
  obtain ⟨Q, hQ, h, hd, hs⟩ := A.common p hp
  obtain ⟨L, hl⟩ := A.realFit Q hQ
  have one (i : Fin 3) :
      |F (A.slot i (A.entry i p)) - L (A.slot i (A.entry i p))| ≤ r := by
    refine ((hs i).compare hl hr).trans (mul_le_of_le_one_left hr ?_)
    linarith [A.half p hp i]
  have k := addError (hd.compare hl hr) (addError (addError (one 0) (one 1)) (one 2))
  have e := hl p h
  have split : L p = L (A.diag p) + ∑ i, L (A.slot i (A.entry i p)) := by
    calc
      _ = L (A.diag p + ∑ i, A.slot i (A.entry i p)) := congrArg L (A.decompose p hp)
      _ = _ := by rw [map_add, map_sum]
  rw [split, Fin.sum_univ_three] at e
  rw [abs_sub_comm] at k
  rw [Fin.sum_univ_three]
  exact (bridge e k).trans (by linarith)

include A in
theorem fit (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ∃ L, Fits μ P (5 * r + b + 39 * c) L := by
  obtain ⟨Q, D, hD, hd⟩ := A.boolean
  choose L hL using fun i => (A.planes i).fixedFit hc
  refine ⟨D.comp A.diag + ∑ i, (L i).comp (A.entry i), fun p hp => ?_⟩
  have one (i : Fin 3) :
      |F (A.slot i (A.entry i p)) - L i (A.entry i p)| ≤ 13 * c := by
    refine (hL i (A.entry i p)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (A.half p hp i) hc]
  have k := addError ((hd p hp).compare hD hb)
    (addError (addError (one 0) (one 1)) (one 2))
  have e := A.compare hr hp
  rw [Fin.sum_univ_three] at e
  simp only [Fin.sum_univ_three, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  exact (bridge e k).trans (by linarith)

end AlbertCover

/-- Restrict to the two central coordinates, then use the defect once. -/
theorem centralFit {μ : E → ℝ} {P S T : Set E} {s t ε : ℝ}
    (a d : E →L[ℝ] E) (ha : ∀ p ∈ P, a p ∈ S) (hd : ∀ p ∈ P, d p ∈ T)
    (h : ∀ p ∈ P, |μ p - (μ (a p) + μ (d p))| ≤ ε)
    (hs : ∃ L, Fits μ S s L) (ht : ∃ L, Fits μ T t L) :
    ∃ L, Fits μ P (s + t + ε) L := by
  obtain ⟨L, hl⟩ := hs
  obtain ⟨M, hm⟩ := ht
  refine ⟨L.comp a + M.comp d, fun p hp => ?_⟩
  rw [add_comm (s+t)]
  exact bridge (h p hp) (addError (hl _ (ha p hp)) (hm _ (hd p hp)))

def exceptionalCost (realThree complexTwo : ℝ) : ℝ :=
  5 * realThree + 41 + 39 * complexTwo

def jordanCost (special realThree complexTwo : ℝ) : ℝ :=
  special + exceptionalCost realThree complexTwo + 1

theorem planeCost : (3 : ℝ) / 2 * (4 * 2 + 3 * 6) = 39 := by norm_num

theorem exceptionalU : exceptionalCost 21173 3177 = 229809 := by norm_num [exceptionalCost]
theorem exceptionalB : exceptionalCost 3019 371 = 29605 := by norm_num [exceptionalCost]
theorem jordanU : jordanCost 9351430 21173 3177 = 9581240 := by
  norm_num [jordanCost, exceptionalU]
theorem jordanB : jordanCost 752253 3019 371 = 781859 := by
  norm_num [jordanCost, exceptionalB]

theorem reduction {μ F : E → ℝ} {P S T : Set E} {s c r ε : ℝ}
    (a d : E →L[ℝ] E) (ha : ∀ p ∈ P, a p ∈ S) (hd : ∀ p ∈ P, d p ∈ T)
    (h : ∀ p ∈ P, |μ p - (μ (a p) + μ (d p))| ≤ ε)
    (hs : ∃ L, Fits μ S (s * ε) L)
    (A : AlbertCover μ F T V (41 * ε) (c * ε) (r * ε))
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ∃ L, Fits μ P (jordanCost s r c * ε) L := by
  rw [show jordanCost s r c * ε =
      s * ε + (5 * (r * ε) + 41 * ε + 39 * (c * ε)) + ε by
        unfold jordanCost exceptionalCost
        ring]
  exact centralFit a d ha hd h hs (A.fit (by positivity) (by positivity) (by positivity))

end EMG.Jordan
