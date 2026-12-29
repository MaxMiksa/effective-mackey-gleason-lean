import EffectiveMackeyGleason.Linearization
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Module

noncomputable section
namespace EMG.ConvexRows
open LinearMap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {J : Y → ℝ} {K B : ℝ}

/-- An arbitrarily large family of exact, bounded load tests. -/
def Tests (J : Y → ℝ) (K : ℝ) :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ f : Fin n → Y, (∀ i, ‖f i‖ ≤ 1) →
    ∑ i, f i = 0 → |∑ i, J (f i)| ≤ n*K

def ticket (J : Y → ℝ) (K : ℝ) (z : Y × ℝ) :=
  ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ ∀ m : ℝ, 0 ≤ m →
    ∃ l : List Y, (∀ y ∈ l, ‖y‖ ≤ 1) ∧ l.sum = m • z.1 ∧
      l.length ≤ m*A+C ∧ (l.map J).sum ≤ m*(z.2-A*K)+C

def prices (J : Y → ℝ) (K : ℝ) : ConvexCone ℝ (Y × ℝ) where
  carrier := {z | ticket J K z}
  smul_mem' := by
    rintro c hc z ⟨A,C,hA,hC,h⟩
    refine ⟨c*A,C,mul_pos hc hA,hC,fun m hm => ?_⟩
    obtain ⟨l,a,b,d,e⟩ := h (m*c) (mul_nonneg hm hc.le)
    refine ⟨l,a,by rw [b,mul_smul];rfl,by linarith,?_⟩
    change _ ≤ m*(c*z.2-c*A*K)+C
    linarith
  add_mem' := by
    rintro x ⟨A,C,hA,hC,h⟩ y ⟨B,D,hB,hD,k⟩
    refine ⟨A+B,C+D,add_pos hA hB,add_nonneg hC hD,fun m hm => ?_⟩
    obtain ⟨l,a,b,d,e⟩ := h m hm
    obtain ⟨r,u,v,w,t⟩ := k m hm
    refine ⟨l++r,?_,by simp [b,v,smul_add],?_,?_⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (a z) (u z)
    · rw [List.length_append,Nat.cast_add]
      linarith
    · rw [List.map_append,List.sum_append,Prod.snd_add]
      linarith

theorem generator (hb : 0 ≤ B) (bound : ∀ y, ‖y‖ ≤ 1 → |J y| ≤ B)
    (K : ℝ) (x : Y) (hx : ‖x‖ ≤ 1) : (x,J x+K) ∈ prices J K := by
  refine ⟨1,1+2*B,by norm_num,by positivity,fun m hm => ?_⟩
  let n := ⌊m⌋₊
  have lo : (n:ℝ) ≤ m := Nat.floor_le hm
  have hi : m < (n:ℝ)+1 := Nat.lt_floor_add_one m
  let y := (m-n) • x
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = (m-n) • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr lo)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr lo) hx).trans (by linarith)
  refine ⟨y :: List.replicate n x,?_,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hy
    · rwa [(List.mem_replicate.mp h).2]
  · simp only [List.sum_cons,List.sum_replicate,Prod.fst]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    unfold y
    module
  · simp only [List.length_cons,List.length_replicate,Nat.cast_add,Nat.cast_one]
    linarith
  · simp only [List.map_cons,List.map_replicate,List.sum_cons,List.sum_replicate,
      nsmul_eq_mul,Prod.snd]
    have t := mul_le_mul_of_nonneg_left (abs_le.mp (bound x hx)).1 (sub_nonneg.mpr lo)
    linarith [(abs_le.mp (bound y hy)).2,mul_le_of_le_one_left hb (show m-n ≤ 1 by linarith)]

omit [NormedSpace ℝ Y] in
theorem test_list (z : J 0 = 0) {n : ℕ}
    (h : ∀ f : Fin n → Y, (∀ i, ‖f i‖ ≤ 1) → ∑ i, f i = 0 → |∑ i, J (f i)| ≤ n*K)
    (l : List Y) (a : ∀ y ∈ l, ‖y‖ ≤ 1) (b : l.sum = 0) (c : l.length ≤ n) :
    -(n*K) ≤ (l.map J).sum := by
  let r := l ++ List.replicate (n-l.length) (0:Y)
  have len : r.length = n := by simp [r,Nat.add_sub_of_le c]
  have ex (s : List Y) (hs : s.length = n) : ∃ f : Fin n → Y, List.ofFn f = s := by
    rw [← hs]
    exact ⟨s.get,List.ofFn_get s⟩
  obtain ⟨f,hf⟩ := ex r len
  have u (i) : ‖f i‖ ≤ 1 := by
    have v : f i ∈ r := hf ▸ List.mem_ofFn.mpr ⟨i,rfl⟩
    rcases List.mem_append.mp v with v | v
    · exact a _ v
    · rw [(List.mem_replicate.mp v).2];simp
  have w := (abs_le.mp (h f u (by rw [← List.sum_ofFn,hf];simp [r,b,List.sum_replicate]))).1
  rw [← List.sum_ofFn,show (fun i => J (f i)) = J ∘ f from rfl,← List.map_ofFn,hf] at w
  simpa [r,z,List.sum_replicate] using w

theorem ticket_nonneg (z : J 0 = 0) (h : Tests J K) (hk : 0 ≤ K) {t : ℝ}
    (w : (0,t) ∈ prices J K) : 0 ≤ t := by
  obtain ⟨A,C,hA,hC,u⟩ := w
  by_contra! bad
  have ht := neg_pos.mpr bad
  obtain ⟨N,hN⟩ := exists_nat_gt ((C+C*K)/(-t)*A+C)
  obtain ⟨n,hn,b⟩ := h N
  have v := hN.trans (show (N:ℝ) < n by exact_mod_cast hn)
  let m := ((n:ℝ)-C)/A
  have large : (C+C*K)/(-t) < m := (lt_div_iff₀ hA).mpr (by linarith)
  have hm : 0 ≤ m := le_trans (by positivity) large.le
  have e : m*A+C = n := by unfold m;rw [div_mul_cancel₀ _ hA.ne'];ring
  obtain ⟨l,a,s,c,f⟩ := u m hm
  change l.sum = m • (0:Y) at s
  rw [smul_zero] at s
  rw [e] at c
  have r := test_list z b l a s (by exact_mod_cast c)
  change _ ≤ m*(t-A*K)+C at f
  linarith [(div_lt_iff₀ ht).mp large,congrArg (· * K) e]

theorem ball_fit (h : Tests J K) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (bound : ∀ y, ‖y‖ ≤ 1 → |J y| ≤ B) (odd : ∀ y, J (-y) = -J y) :
    ∃ L : Y →L[ℝ] ℝ, ∀ y, ‖y‖ ≤ 1 → |J y-L y| ≤ K := by
  have z : J 0 = 0 := by have v := odd 0;rw [neg_zero] at v;linarith
  let p := (snd ℝ Y ℝ).toPMap (ker (fst ℝ Y ℝ))
  have nonneg : ∀ x : p.domain, x.val ∈ prices J K → 0 ≤ p x := by
    rintro ⟨⟨x,t⟩,hx⟩ w
    change x = 0 at hx
    subst x
    exact ticket_nonneg z h hk w
  have dense : ∀ y : Y × ℝ, ∃ x : p.domain, (x : Y × ℝ) + y ∈ prices J K := by
    rintro ⟨y,t⟩
    let r := ‖y‖+1
    have hr : 0 < r := by unfold r;positivity
    have u : ‖r⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
      unfold r;linarith
    refine ⟨⟨(0,r*(J (r⁻¹ • y)+K)-t),rfl⟩,?_⟩
    have a := (prices J K).smul_mem hr (generator hb bound K _ u)
    simpa [Prod.smul_mk,smul_eq_mul,smul_inv_smul₀ hr.ne'] using a
  obtain ⟨g,he,hg⟩ := riesz_extension (prices J K) p nonneg dense
  have hg' (t : ℝ) : g (0,t) = t := he ⟨(0,t),rfl⟩
  let f := -g.comp (inl ℝ Y ℝ)
  have up (x : Y) (hx : ‖x‖ ≤ 1) : f x ≤ J x + K := by
    change -g (x,0) ≤ _
    have a := hg _ (generator hb bound K x hx)
    rw [show (x,J x+K) = (x,0)+(0,J x+K) by simp,map_add,hg'] at a
    linarith
  have fit (x : Y) (hx : ‖x‖ ≤ 1) : |J x-f x| ≤ K := by
    have v := up (-x) (by simpa using hx)
    rw [map_neg,odd] at v
    exact abs_le.mpr ⟨by linarith [up x hx],by linarith⟩
  have bd (x : Y) : ‖f x‖ ≤ (B+K)*‖x‖ := by
    by_cases e : x = 0
    · simp [e]
    have pos := norm_pos_iff.mpr e
    have a : ‖‖x‖⁻¹ • x‖ ≤ 1 := by simp [norm_smul,pos.ne']
    have b := abs_le.mp (bound _ a)
    have c := abs_le.mp (fit _ a)
    have u : |f (‖x‖⁻¹ • x)| ≤ B+K := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos] at u
    rw [Real.norm_eq_abs,mul_comm];exact u
  exact ⟨f.mkContinuous _ bd,fit⟩

end EMG.ConvexRows
