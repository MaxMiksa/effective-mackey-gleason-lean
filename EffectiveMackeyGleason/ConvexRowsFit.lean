import EffectiveMackeyGleason.ConvexRowsMean
import EffectiveMackeyGleason.ConvexRowsCone
import EffectiveMackeyGleason.SharpCapacity

noncomputable section
namespace EMG.ConvexRows
open SharpCapacity

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}
  {C : Chart S Y} {p : X} {x : Y}

structure Retract (Y Z : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  incl : Y →L[ℝ] Z
  cut : Z →L[ℝ] Y
  left : ∀ x, cut (incl x) = x
  up : ∀ x, ‖incl x‖ ≤ ‖x‖
  down : ∀ z, ‖cut z‖ ≤ ‖z‖

theorem graph_tests (graphs : Expanders) (transport : Transport Z) (r : Retract Y Z)
    (d : Values C g B ε) : Tests (center C g) (192*ε) := by
  intro N
  obtain ⟨n,m,hn,s,gap⟩ := graphs N
  refine ⟨n,hn,fun f hf hz => ?_⟩
  letI : NeZero n := ⟨by omega⟩
  have cap : 0 < 1/6-SharpCapacity.capacity := by linarith [kappa_eq,kappa_bounds.2]
  obtain ⟨j,b,e⟩ := flow_eta gap transport (fun i => r.incl (f i))
    (by rw [← map_sum,hz,map_zero]) (fun i => (r.up _).trans (hf i)) _ cap
  let u := fun z => (6:ℝ) • r.cut z
  let a := fun i k => u (signed j (s (i,k)))
  have unit (i k) : ‖a i k‖ ≤ 1 := by
    unfold a u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6)]
    have v := r.down (signed j (s (i,k)))
    have w : ‖signed j (s (i,k))‖ ≤ 1/6 := by
      unfold signed
      split
      · linarith [b (s (i,k)).1]
      · rw [norm_neg]; linarith [b (s (i,k)).1]
    linarith
  have load (i) : ∑ k, a i k = (6:ℝ) • f i := by
    unfold a u
    rw [← Finset.smul_sum,← map_sum,incidence,e,r.left]
  have z := SharpCapacity.cancellation s j (F:=fun y => center C g (u y))
    (by intro y; simp [u,center_neg])
  have t := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => vertex d (hf i) (a i) (unit i) (load i)))
  change ∑ i, ∑ k, center C g (a i k) = 0 at z
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  simpa only [div_eq_mul_inv,← Finset.sum_mul,z,zero_mul,sub_zero] using t

theorem fit_center (graphs : Expanders) (transport : Transport Z) (r : Retract Y Z)
    (d : Values C g B ε) :
    ∃ L : Y →L[ℝ] ℝ, ∀ y, ‖y‖ ≤ 1 → |center C g y - L y| ≤ 192*ε := by
  have he := d.data.error_nonneg
  have hb := d.data.bound_nonneg
  exact ball_fit (graph_tests graphs transport r d) (by positivity)
    (show 0 ≤ B+2*ε by positivity) (fun _ => center_bound d) (center_neg C g)

/-- Equal mixing with a tail copy and two orthogonal opposite rectangles. -/
def Recovery (C : Chart S Y) (p : X) (x : Y) :=
  ‖x‖ ≤ 1 ∧ ∃ a b c t u v,
    S.proj a ∧ S.proj b ∧ C.null b ∧ S.orth a b ∧ p = a+b ∧
    S.proj c ∧ C.null c ∧ S.orth a c ∧ S.orth t u ∧ a+c = t+u ∧
    C.col 1 (-((2:ℝ)⁻¹ • x)) v ∧ Cancel S C.null t v ∧
    ∃ w, C.col 1 (-((2:ℝ)⁻¹ • x)) w ∧ Cancel S C.null u w

theorem recover (d : Values C g B ε) (h : Recovery C p x) :
    |g p - center C g x| ≤ 23*ε := by
  obtain ⟨hx,a,b,c,t,u,v,ha,hb,zb,o,rfl,hc,zc,s,k,e,hv,cv,w,hw,cw⟩ := h
  have a₁ := d.data.add _ _ ha hb o
  have a₂ := d.data.add _ _ ha hc s
  have a₃ := d.data.add _ _ cv.1 cw.1 k
  unfold defect at a₁ a₂ a₃
  rw [d.zero _ hb zb] at a₁
  rw [d.zero _ hc zc,e] at a₂
  have b₁ := center_error d hv
  have b₂ := center_error d hw
  rw [center_neg] at b₁ b₂
  have l := cancellation d cv
  have m := cancellation d cw
  have n := half_center d hx
  rw [abs_le] at a₁ a₂ a₃ b₁ b₂ l m n ⊢
  constructor <;> linarith only [a₁,a₂,a₃,b₁,b₂,l,m,n]

theorem rectangle (graphs : Expanders) (transport : Transport Z) (r : Retract Y Z)
    (d : Values C g B ε) :
    ∃ L : Y →L[ℝ] ℝ, ∀ p x, Recovery C p x → |g p - L x| ≤ 215*ε := by
  obtain ⟨L,hL⟩ := fit_center graphs transport r d
  refine ⟨L,fun p x h => ?_⟩
  have a := abs_le.mp (recover d h)
  have b := abs_le.mp (hL x h.1)
  rw [abs_le]
  constructor <;> linarith

end EMG.ConvexRows
