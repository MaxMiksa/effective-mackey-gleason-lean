import EffectiveMackeyGleason.TailFlow
import EffectiveMackeyGleason.TailOdd
import EffectiveMackeyGleason.ConvexRowsCone

noncomputable section
namespace EMG.Tail
open LinearMap ConvexRows
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}
  {C : Chart S Y} {p : X} {x : Y}

/-- Separation at the lower endpoint controls every representative,
including non-extremizers. No regularity of the endpoint is required. -/
theorem half_fit (flow : Flows Y (1/32)) (d : Values C g B ε) :
    ∃ L : Y →L[ℝ] ℝ, ‖L‖ ≤ 2*B+140*ε ∧
      ∀ x, ‖x‖ ≤ 1 → ∀ p, C.half x p → |2*g p-L x| ≤ 140*ε := by
  let K := 140*ε
  have hk : 0 ≤ K := mul_nonneg (by norm_num) d.data.error_nonneg
  have hb : 0 ≤ 2*B := mul_nonneg (by norm_num) d.data.bound_nonneg
  let p := (snd ℝ Y ℝ).toPMap (ker (fst ℝ Y ℝ))
  have nonneg : ∀ x : p.domain, x.val ∈ prices (lower C g) K → 0 ≤ p x := by
    rintro ⟨⟨x,t⟩,hx⟩ w
    change x = 0 at hx
    subst x
    exact ticket_nonneg (lower_zero d) (tests flow d) hk w
  have dense : ∀ y : Y × ℝ, ∃ x : p.domain, (x : Y × ℝ) + y ∈ prices (lower C g) K := by
    rintro ⟨y,t⟩
    let r := ‖y‖+1
    have hr : 0 < r := by unfold r;positivity
    have u : ‖r⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
      unfold r;linarith
    refine ⟨⟨(0,r*(lower C g (r⁻¹ • y)+K)-t),rfl⟩,?_⟩
    have a := (prices (lower C g) K).smul_mem hr (generator hb (fun _ => lower_bound d) K _ u)
    simpa [Prod.smul_mk,smul_eq_mul,smul_inv_smul₀ hr.ne'] using a
  obtain ⟨G,he,hg⟩ := riesz_extension (prices (lower C g) K) p nonneg dense
  have hg' (t : ℝ) : G (0,t) = t := he ⟨(0,t),rfl⟩
  let f := -G.comp (inl ℝ Y ℝ)
  have up (x : Y) (hx : ‖x‖ ≤ 1) : f x ≤ lower C g x + K := by
    change -G (x,0) ≤ _
    have a := hg _ (generator hb (fun _ => lower_bound d) K x hx)
    rw [show (x,lower C g x+K) = (x,0)+(0,lower C g x+K) by simp,map_add,hg'] at a
    linarith
  have one (x : Y) (hx : ‖x‖ ≤ 1) (p : X) (hp : C.half x p) : f x ≤ 2*g p+K := by
    have a := le_upper d (C.neg hp)
    rw [d.neg p (C.proj hp)] at a
    have b := up x hx
    unfold lower at b
    linarith
  have fit (x : Y) (hx : ‖x‖ ≤ 1) (p : X) (hp : C.half x p) :
      |2*g p-f x| ≤ K := by
    have v := one (-x) (by simpa using hx) _ (C.neg hp)
    rw [map_neg,d.neg p (C.proj hp)] at v
    exact abs_le.mpr ⟨by linarith [one x hx p hp],by linarith⟩
  have bd (x : Y) : ‖f x‖ ≤ (2*B+K)*‖x‖ := by
    by_cases e : x = 0
    · simp [e]
    have pos := norm_pos_iff.mpr e
    have a : ‖‖x‖⁻¹ • x‖ ≤ 1 := by simp [norm_smul,pos.ne']
    obtain ⟨r,hr⟩ := C.exists_half _ a
    have b := abs_le.mp (d.data.bound _ (C.proj hr))
    have c := abs_le.mp (fit _ a _ hr)
    have u : |f (‖x‖⁻¹ • x)| ≤ 2*B+K := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos] at u
    rw [Real.norm_eq_abs,mul_comm];exact u
  exact ⟨f.mkContinuous _ bd,ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hb hk) bd,fit⟩

/-- Remove the invisible summand, mix with a tail copy and cancel the
two equal rectangles independently. -/
def Recovery (C : Chart S Y) (p : X) (x : Y) :=
  ‖x‖ ≤ 1 ∧ ∃ a b t u v w, S.proj b ∧ C.null b ∧ S.orth a b ∧ p = a+b ∧
    Exchange S C.null a t u ∧ C.half (-x) v ∧ Cancel S C.null t v ∧
    C.half (-x) w ∧ Cancel S C.null u w

theorem rectangle (flow : Flows Y (1/32)) (d : Values C g B ε) :
    ∃ L : Y →L[ℝ] ℝ, ‖L‖ ≤ 2*B+140*ε ∧
      ∀ p x, Recovery C p x → |g p-L x| ≤ 147*ε := by
  obtain ⟨L,norm,fit⟩ := half_fit flow d
  refine ⟨L,norm,fun p x h => ?_⟩
  obtain ⟨hx,a,b,t,u,v,w,hb,z,o,rfl,e,hv,cv,hw,cw⟩ := h
  have i := d.data.add _ _ e.1 hb o
  unfold defect at i
  rw [d.zero _ hb z,abs_le] at i
  have j := abs_le.mp (exchange d e)
  have k := abs_le.mp (cancellation d cv)
  have l := abs_le.mp (cancellation d cw)
  have m := fit _ (by simpa using hx : ‖-x‖ ≤ 1) v hv
  have n := fit _ (by simpa using hx : ‖-x‖ ≤ 1) w hw
  rw [map_neg,abs_le] at m n
  rw [abs_le]
  constructor <;> linarith only [i,j,k,l,m,n]

theorem double_odd_fit (flow : Flows Y (1/32)) (d : Data S g B ε)
    (T F : Reflection S) (C : Chart S Y)
    (comm : ∀ p, T.act (F.act p) = F.act (T.act p))
    (null : ∀ p, S.proj p → C.null p → T.act p = p ∨ F.act p = p)
    (flip : ∀ p, S.proj p → C.flip p = F.act p) :
    ∃ L : Y →L[ℝ] ℝ, ‖L‖ ≤ 2*B+140*ε ∧
      ∀ p x, Recovery C p x → |both g T.act F.act p-L x| ≤ 147*ε :=
  rectangle flow (values d T F C comm null flip)

end EMG.Tail
