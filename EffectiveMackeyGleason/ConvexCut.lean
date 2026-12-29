import EffectiveMackeyGleason.TracialCut

noncomputable section
namespace EMG.TracialCut
open Operator Averaging Finset
variable {A I : Type*} [CStarAlgebra A] (T : State A) {s : Finset I} {a : I → ℝ}

def cost (T : State A) (s : Finset I) (a : I → ℝ) (p : I → A) (x : A) :=
  ∑ i ∈ s, a i * score T x (p i)

def gain (T : State A) (s : Finset I) (a : I → ℝ) (p : I → A) (x : A) :=
  ∑ i ∈ s, a i * energy T x (p i)

theorem variance (x y : A) (l r : ℝ) (h : l+r=1) :
    T.t ((l • x + r • y)*star (l • x + r • y)) ≤
      l*T.t (x*star x) + r*T.t (y*star y) + (-(l*r))*T.t ((x-y)*star (x-y)) := by
  simp only [star_add,star_sub,star_smul,star_trivial,add_mul,mul_add,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,map_add,map_sub,map_smul,smul_eq_mul]
  rw [show l = 1-r by linarith]
  exact le_of_eq (by ring)

theorem score_combo (x y p : A) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (h : l+r=1) :
    score T (l • x + r • y) p ≤ l*score T x p + r*score T y p := by
  have e : (l • x+r • y)*p - p*(l • x+r • y) =
      l • (x*p-p*x) + r • (y*p-p*y) := by
    rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      smul_sub,smul_sub]
    abel
  rw [score,e]
  exact (variance T _ _ _ _ h).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hl hr)) (T.pos _)))

theorem cost_convex (p : I → A) (ha : ∀ i ∈ s, 0 ≤ a i) (B : ℝ) :
    Convex ℝ {x | cost T s a p x ≤ B} := by
  intro x hx y hy l r hl hr h
  change cost T s a p x ≤ B at hx
  change cost T s a p y ≤ B at hy
  change cost T s a p (l • x + r • y) ≤ B
  calc
    _ ≤ l*cost T s a p x + r*cost T s a p y := by
      rw [cost,cost,cost,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [mul_left_comm l, mul_left_comm r,← mul_add]
      exact mul_le_mul_of_nonneg_left (score_combo T x y _ hl hr h) (ha i hi)
    _ ≤ l*B+r*B := add_le_add (mul_le_mul_of_nonneg_left hx hl) (mul_le_mul_of_nonneg_left hy hr)
    _ = B := by rw [← add_mul,h,one_mul]

theorem continuous_cost (s : Finset I) (a : I → ℝ) (p : I → A) : Continuous (cost T s a p) := by
  apply continuous_finset_sum
  intro i _
  let g : A → A := fun x => x * p i - p i * x
  have h : Continuous g := (continuous_id.mul continuous_const).sub
    (continuous_const.mul continuous_id)
  exact continuous_const.mul (T.t.continuous.comp (h.mul h.star))


theorem score_scale (z : ℂ) (x p : A) :
    score T (z • x) p = ‖z‖^2 * score T x p := by
  rw [score,score,smul_mul_assoc,mul_smul_comm,← smul_sub,star_smul,smul_mul_assoc,
    mul_smul_comm,smul_smul,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.coe_smul,map_smul,smul_eq_mul]

theorem score_add (x y p : A) :
    score T (x+y) p ≤ 2*(score T x p + score T y p) := by
  let X := x*p-p*x
  let Y := y*p-p*y
  have e : (x+y)*p - p*(x+y) = X + Y := by unfold X Y; rw [add_mul,mul_add]; abel
  rw [score,e]
  change _ ≤ 2*(T.t (X*star X) + T.t (Y*star Y))
  have pos := T.pos (X-Y)
  simp only [star_add,star_sub,add_mul,mul_add,sub_mul,mul_sub,map_sub,map_add] at pos ⊢
  linarith

theorem cost_parts (s : Finset I) (p : I → A) (ha : ∀ i ∈ s, 0 ≤ a i) (x y : A) :
    cost T s a p (x+Complex.I • y) ≤ 2*(cost T s a p x + cost T s a p y) := by
  rw [cost,cost,cost,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add,mul_left_comm]
  have q := score_add T x (Complex.I • y) (p i)
  rw [score_scale,Complex.norm_I,one_pow,one_mul] at q
  exact mul_le_mul_of_nonneg_left q (ha i hi)

def Spectral (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ x : A, IsSelfAdjoint x → ‖x‖ ≤ 1 →
    x ∈ closure (convexHull ℝ {y : A | ∃ d, Projection d ∧ y = d+d-1})

theorem mirror_score (x p : A) : score T (x+x-1) p = 4 * score T x p := by
  have e : (x+x-1)*p-p*(x+x-1) = (x*p-p*x)+(x*p-p*x) := by
    rw [sub_mul,add_mul,one_mul,mul_sub,mul_add,mul_one]; abel
  rw [score,score,e]
  simp only [star_add,add_mul,mul_add,map_add]
  ring

theorem spectral_bound (sp : Spectral A) (p : I → A) (ha : ∀ i ∈ s, 0 ≤ a i)
    {B : ℝ} (h : ∀ e, Projection e → cost T s a p e ≤ B)
    {x : A} (hx : IsSelfAdjoint x) (b : ‖x‖ ≤ 1) : cost T s a p x ≤ 4*B := by
  refine closure_minimal (convexHull_min ?_ (cost_convex T p ha (4*B)))
    (isClosed_le (continuous_cost T s a p) continuous_const) (sp x hx b)
  rintro _ ⟨d,hd,rfl⟩
  change cost T s a p _ ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (h d hd) (by norm_num : (0:ℝ) ≤ 4))
  rw [cost,cost,mul_sum]
  exact sum_le_sum fun i _ => by rw [mirror_score,mul_left_comm]

omit T in
theorem split_unit (u : unitary A) :
    ∃ x y : A, IsSelfAdjoint x ∧ ‖x‖ ≤ 1 ∧ IsSelfAdjoint y ∧ ‖y‖ ≤ 1 ∧
      u.val = x + Complex.I • y := by
  let h : ℂ := 1/2
  let k : ℂ := -Complex.I*h
  have nh : ‖h‖ = 1/2 := by simp [h,norm_div]
  have nk : ‖k‖ = 1/2 := by simp [k,norm_mul,nh]
  have hu := unit_le u
  refine ⟨h • (u.val+star u.val),k • (u.val-star u.val),?_,?_,?_,?_,?_⟩
  · change star _ = _
    simp [h,star_smul,Complex.star_def,add_comm]
  · rw [norm_smul,nh]
    linarith [norm_add_le u.val (star u.val),norm_star u.val]
  · change star _ = _
    have ek : star k = -k := by simp [k,h,Complex.star_def]
    rw [star_smul,ek,star_sub,star_star,neg_smul,← smul_neg,neg_sub]
  · rw [norm_smul,nk]
    linarith [norm_sub_le u.val (star u.val),norm_star u.val]
  · have e : Complex.I*k = h := by simp [k,← mul_assoc]
    rw [smul_smul,e,← smul_add,show u.val+star u.val+(u.val-star u.val) = u.val+u.val by abel,← two_smul ℂ,smul_smul]
    simp [h]

theorem unit_bound (sp : Spectral A) (p : I → A) (ha : ∀ i ∈ s, 0 ≤ a i)
    {B : ℝ} (h : ∀ e, Projection e → cost T s a p e ≤ B)
    (u : unitary A) : cost T s a p u.val ≤ 16*B := by
  obtain ⟨x,y,hx,bx,hy,by',eq⟩ := split_unit u
  rw [eq]
  exact (cost_parts T s p ha x y).trans (by
    linarith [spectral_bound T sp p ha h hx bx,spectral_bound T sp p ha h hy by'])

end EMG.TracialCut
