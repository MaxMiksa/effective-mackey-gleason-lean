import EffectiveMackeyGleason.Jordan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Compact

/-! Bounded data yield simultaneous layer values via closed projection.
No continuity of the data is required. -/

noncomputable section
namespace EMG.Jordan.Albert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Budget (Q : Set E) (r : ℝ) (x : E) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (p : Fin n → E), (∀ i, p i ∈ Q) ∧
    (∑ i, |a i|) ≤ r ∧ x = ∑ i, a i • p i

variable {Q R : Set E} {r s : ℝ} {x y : E}

theorem Budget.zero (hr : 0 ≤ r) : Budget Q r 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simpa, by simp⟩

theorem Budget.atom (hx : x ∈ Q) (a : ℝ) : Budget Q |a| (a • x) :=
  ⟨1, fun _ => a, fun _ => x, fun _ => hx, by simp, by simp⟩

theorem Budget.add (hx : Budget Q r x) (hy : Budget Q s y) : Budget Q (r+s) (x+y) := by
  obtain ⟨n,a,p,hp,ha,rfl⟩ := hx
  obtain ⟨m,b,q,hq,hb,rfl⟩ := hy
  refine ⟨n+m,Fin.append a b,Fin.append p q,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa using hp i
    | right j => simpa using hq j
  · simpa [Fin.sum_univ_add] using add_le_add ha hb
  · rw [Fin.sum_univ_add]
    simp

theorem Layers.enlarge {μ : E → ℝ} {v : ℝ} (h : Jordan.Layers μ Q x v r)
    (sub : Q ⊆ R) : Jordan.Layers μ R x v r := by
  refine closure_mono ?_ h
  rintro z ⟨n,a,p,hp,ha,e⟩
  exact ⟨n,a,p,fun i => sub (hp i),ha,e⟩

theorem layerValue {μ : E → ℝ} {B : ℝ} (hb : 0 ≤ B) (bound : ∀ p ∈ Q, |μ p| ≤ B)
    (hx : x ∈ closure {z | Budget Q r z}) : ∃ v, Jordan.Layers μ Q x v r := by
  let I := Set.Icc (-(r*B)) (r*B)
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let T := {z : E × I | Jordan.Layers μ Q z.1 z.2.val r}
  have closed : IsClosed T :=
    isClosed_closure.preimage (continuous_fst.prodMk continuous_snd.subtype_val)
  have sub : {z | Budget Q r z} ⊆ Prod.fst '' T := by
    rintro z ⟨n,a,p,hp,ha,rfl⟩
    let v := ∑ i, a i * μ (p i)
    have hv : v ∈ I := by
      apply abs_le.mp
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (bound _ (hp i)) (abs_nonneg _)
    exact ⟨(_,⟨v,hv⟩),subset_closure ⟨n,a,p,hp,ha,rfl⟩,rfl⟩
  obtain ⟨z,hz,e⟩ := (isClosedMap_fst_of_compactSpace _ closed).closure_subset_iff.mpr sub hx
  exact ⟨z.2.val,e ▸ (show Jordan.Layers μ Q z.1 z.2.val r from hz)⟩

/-- At each step the residual radius is halved. The budget factor is one
for positive diagonal fields and two for signed off-diagonal fields. -/
theorem peelClosure (D : ℝ → Set E) (k : ℝ) (hk : 0 ≤ k)
    (size : ∀ t, 0 ≤ t → ∀ z ∈ D t, ‖z‖ ≤ t)
    (peel : ∀ t, 0 ≤ t → ∀ z ∈ D t, ∃ w ∈ D (t/2), Budget Q (k*(t/2)) (z-w))
    (hr : 0 ≤ r) (hx : x ∈ D r) : x ∈ closure {z | Budget Q (k*r) z} := by
  have step (n : ℕ) : ∀ t, 0 ≤ t → ∀ z ∈ D t, ∃ w, Budget Q (k*t) w ∧
      ‖z-w‖ ≤ (1/2 : ℝ)^n * t := by
    induction n with
    | zero =>
      intro t ht z hz
      exact ⟨0,Budget.zero (mul_nonneg hk ht),by simpa using size t ht z hz⟩
    | succ n ih =>
      intro t ht z hz
      obtain ⟨w,hw,h⟩ := peel t ht z hz
      obtain ⟨v,hv,e⟩ := ih _ (by positivity : 0 ≤ t/2) w hw
      refine ⟨z-w+v,?_,?_⟩
      · simpa only [show k*(t/2)+k*(t/2) = k*t by ring] using h.add hv
      · rw [show z-(z-w+v) = w-v by abel, pow_succ, mul_assoc]
        simpa only [one_div,inv_mul_eq_div] using e
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const r
  rw [zero_mul] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w,hw,e⟩ := step n r hr x hx
  exact ⟨w,hw,by rw [dist_eq_norm]; exact e.trans_lt hn⟩

end EMG.Jordan.Albert
