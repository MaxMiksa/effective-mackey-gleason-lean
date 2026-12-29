import EffectiveMackeyGleason.SharpScalar

noncomputable section
namespace EMG.SharpField
open Real SharpScalar

variable {X : Type*} {f g : X → ℝ} {a b c d e H K M N u v w : ℝ}

def chord (a b : ℝ) := √(1+b^2-2*a*b)

theorem spectral_cost {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 0)
    (ht : l+r = 1-b) (hp : l*r = -b*((1-a)/2)) :
    |l| + |r| = chord a b := by
  rw [abs_of_nonneg hl, abs_of_nonpos hr]
  have h : 1+b^2-2*a*b = (l + -r)^2 := by
    nlinarith [congrArg (fun t : ℝ => t^2) ht]
  rw [chord,h,sqrt_sq (by linarith)]

theorem bisector {t : ℝ} (ha : 0 ≤ a) (ht : -1 < t) (hs : 2*a^2 - 1 ≤ t) :
    0 ≤ a*√(2/(1+t)) ∧ a*√(2/(1+t)) ≤ 1 := by
  have hp : 0 < 1+t := by linarith
  have hn : 0 ≤ 2/(1+t) := by positivity
  refine ⟨by positivity,?_⟩
  have h : (a*√(2/(1+t)))^2 ≤ 1 := by
    rw [mul_pow,sq_sqrt hn,← mul_div_assoc,div_le_iff₀ hp]
    linarith
  nlinarith

theorem bloch_angle : 2*(0.88807:ℝ)^2 - 1 < 1/√3 := by
  have h : √3 ≤ (1.732051:ℝ) := sqrt_le_iff.mpr (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem zero_planes {x y : ℝ} (hx : |x| ≤ 0.61803) (hy : |y| ≤ 0.61803) :
    (x-y)^2/2 ≤ (1-0.61803)/2 ∨ (x+y)^2/2 ≤ (1-0.61803)/2 := by
  have small : ∀ t : ℝ, -0.61803 ≤ t → t ≤ 0.61803 → t^2/2 ≤ (1-0.61803)/2 := by
    intro t l r
    nlinarith
  obtain ⟨i,j⟩ := abs_le.mp hx
  obtain ⟨k,l⟩ := abs_le.mp hy
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with g|g
  · left; apply small <;> linarith
  · right; apply small <;> linarith
  · right; apply small <;> linarith
  · left; apply small <;> linarith

theorem thirteen_axes {x y z t : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 ≤ z)
    (unit : x^2+y^2+z^2 = 1) (one : x ≤ t) (two : x+y ≤ √2*t)
    (three : x+y+z ≤ √3*t) : 0.886 ≤ t := by
  by_contra! h
  have ht : 0 ≤ t := by linarith
  have h₂ : x+y ≤ 1.414214*0.886 := by
    apply two.trans
    exact mul_le_mul (sqrt_le_iff.mpr (by norm_num)) h.le ht (by norm_num)
  have h₃ : x+y+z ≤ 1.732051*0.886 := by
    apply three.trans
    exact mul_le_mul (sqrt_le_iff.mpr (by norm_num)) h.le ht (by norm_num)
  have l : 1 ≤ 0.886*(x+0.414214*y+0.317837*z) := by
    linarith [mul_le_mul_of_nonneg_left (one.trans h.le) (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hyz),mul_le_mul_of_nonneg_left h₃ hz]
  linarith [sq_nonneg (x-0.886),sq_nonneg (y-0.886*0.414214),sq_nonneg (z-0.886*0.317837)]

/-- A fixed-frame spectral decomposition, including the one-vector case. -/
def Step (f : X → ℝ) (x z : X) (b w H e : ℝ) : Prop :=
  ∃ (p q : X) (l r : ℝ), |l|+|r| = w ∧
    |f x - b*f z - l*f p - r*f q| ≤ H*e*(1+b+w)

theorem step_of_relation {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : X → E} {x z p q : X} {l r : ℝ}
    (s : Relation (I := Fin 4) A f (H*e)) (hb : 0 ≤ b)
    (eq : A x - b • A z - l • A p - r • A q = 0) (cost : |l|+|r| = w) :
    Step f x z b w H e := by
  refine ⟨p,q,l,r,cost,?_⟩
  have h := s ![x,z,p,q] ![1,-b,-l,-r] (by
    simp [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] at eq ⊢
    exact eq)
  simpa [Fin.sum_univ_succ,sub_eq_add_neg,abs_of_nonneg hb,← cost,add_assoc] using h

theorem Step.bound {x z : X} (h : Step f x z b w H e) (hm : ∀ y, |f y| ≤ M)
    (hb : 0 ≤ b) : |f x| ≤ b*|f z| + w*M + H*e*(1+b+w) := by
  obtain ⟨p,q,l,r,cost,err⟩ := h
  have hl : |l*f p| ≤ |l| *M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hm _) (abs_nonneg _)
  have hr : |r*f q| ≤ |r| *M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hm _) (abs_nonneg _)
  have hz : |b*f z| = b*|f z| := by rw [abs_mul,abs_of_nonneg hb]
  rw [← cost,add_mul]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hl,abs_le.mp hr,abs_le.mp err,abs_le.mp hz.le,
    congrArg (fun t => H*e*(1+b+t)) cost]


theorem Step.relax {x z : X} (h : Step f x z b w H e) (hm : ∀ y, |f y| ≤ M)
    (hb : 0 ≤ b) (hw : w ≤ u) (hH : 0 ≤ H) (he : 0 ≤ e) :
    |f x| ≤ b*|f z| + u*M + H*e*(1+b+u) := by
  apply (h.bound hm hb).trans
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hw ((abs_nonneg _).trans (hm x))))
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

def Peak (f : X → ℝ) (M : ℝ) : Prop :=
  IsLUB (Set.range fun x => |f x|) M

theorem Peak.up (h : Peak f M) (x : X) : |f x| ≤ M := h.1 ⟨x,rfl⟩

theorem Peak.le (h : Peak f M) (k : ∀ x, |f x| ≤ N) : M ≤ N :=
  h.2 (Set.forall_mem_range.mpr k)

theorem absorb {q F : ℝ} (he : 0 ≤ e) (hq : q < 1)
    (fee : F ≤ (1-q)*N) (est : M ≤ q*M + F*e) : M ≤ N*e := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-q by linarith)
  linarith [mul_le_mul_of_nonneg_right fee he]

def TwoAngles (f : X → ℝ) (a b d K H e : ℝ) : Prop :=
  ∀ x, ∃ z r, Step f x z b (chord a b) H e ∧
    Step f z r d (chord a d) H e ∧ |f r| ≤ K*e

theorem two_angles (hm : Peak f M) (h : TwoAngles f a b d K H e)
    (he : 0 ≤ e) (hH : 0 ≤ H) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : chord a b ≤ u) (hv : chord a d ≤ v)
    (hq : u+b*v < 1)
    (fee : b*d*K+H*(1+b+u+b*(1+d+v)) ≤ (1-(u+b*v))*N) :
    M ≤ N*e := by
  apply absorb he hq fee
  apply hm.le
  intro x
  obtain ⟨z,r,s,t,l⟩ := h x
  have zz : |f z| ≤ d*(K*e)+v*M+H*e*(1+d+v) := by
    linarith [t.relax hm.up hd hv hH he,mul_le_mul_of_nonneg_left l hd]
  linarith [s.relax hm.up hb hu hH he,mul_le_mul_of_nonneg_left zz hb]

def Third (f : X → ℝ) (t C H e : ℝ) : Prop :=
  ∀ x, ∃ z, Step f x z t (chord (1/3) t) H e ∧ |f z| ≤ (3*C+2)*e

theorem third (hm : Peak f M) (h : Third f b K H e)
    (he : 0 ≤ e) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hu : chord (1/3) b ≤ u) (hq : u < 1)
    (fee : b*(3*K+2)+H*(1+b+u) ≤ (1-u)*N) : M ≤ N*e := by
  apply absorb he hq fee
  apply hm.le
  intro x
  obtain ⟨z,s,l⟩ := h x
  linarith [s.relax hm.up hb hu hH he,mul_le_mul_of_nonneg_left l hb]

def weight (c : ℝ) := (1+c)/2

structure Mirror (f : X → ℝ) (z : X) (c K H e : ℝ) : Prop where
  split : ∃ z₀ z₁ z₂ r y : X, |f z - f z₀ - f z₁| ≤ e ∧ |f z₀| ≤ e ∧
    |f z₁ - f z₂| ≤ 2*e ∧ |f r| ≤ K*e ∧
    |(f z₁+f z₂)/2 - weight c*f r - (1-weight c)*f y| ≤ 2*H*e

theorem Mirror.bound {z : X} (h : Mirror f z c K H e)
    (hm : Peak f M) (lo : 0 ≤ weight c) (hi : weight c ≤ 1) :
    |f z| ≤ (1-weight c)*M + (weight c*K+2*H+3)*e := by
  obtain ⟨z₀,z₁,z₂,r,y,j,l,d,k,s⟩ := h.split
  have hr : |weight c*f r| ≤ weight c*(K*e) := by
    rw [abs_mul,abs_of_nonneg lo]; exact mul_le_mul_of_nonneg_left k lo
  have hy : |(1-weight c)*f y| ≤ (1-weight c)*M := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hi)]
    exact mul_le_mul_of_nonneg_left (hm.up y) (sub_nonneg.mpr hi)
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp j,abs_le.mp l,abs_le.mp d,abs_le.mp s,
    abs_le.mp hr,abs_le.mp hy]

def PlaneTest (f : X → ℝ) (c b K H e : ℝ) : Prop :=
  ∀ x, ∃ z, Step f x z b (chord c b) H e ∧ Mirror f z c K H e

theorem plane_test (hm : Peak f M) (h : PlaneTest f c b K H e)
    (he : 0 ≤ e) (hH : 0 ≤ H) (hb : 0 ≤ b) (hu : chord c b ≤ u)
    (lo : 0 ≤ weight c) (hi : weight c ≤ 1) :
    M ≤ (u+b*(1-weight c))*M + (H*(1+3*b+u)+b*(weight c*K+3))*e := by
  apply hm.le
  intro x
  obtain ⟨z,s,t⟩ := h x
  linarith [s.relax hm.up hb hu hH he,mul_le_mul_of_nonneg_left (t.bound hm lo hi) hb]

theorem planes {L : ℝ} (hm : Peak f M) (hn : Peak g N)
    (h : PlaneTest f c b 41 H e) (j : PlaneTest g c b 24 H e)
    (he : 0 ≤ e) (hH : 0 ≤ H) (hb : 0 ≤ b) (hu : chord c b ≤ u)
    (lo : 0 ≤ weight c) (hi : weight c ≤ 1)
    (hq : u+b*(1-weight c) < 1)
    (fee : 2*H*(1+3*b+u)+b*(weight c*(41+24)+6) ≤ (1-(u+b*(1-weight c)))*L) :
    M+N ≤ L*e := by
  apply absorb he hq fee
  linarith [plane_test hm h he hH hb hu lo hi,plane_test hn j he hH hb hu lo hi]

def anchors (H : ℝ) : ℝ := 41+3*(24+(41+1)/2)+4*(41+2*24+4*H)+7

theorem anchors_eq : anchors H = 539+16*H := by unfold anchors; ring

theorem complexOddU (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.88807 0.525 0.85 (41+2*24+2) 150 e) :
    M ≤ 3135*e := by
  apply two_angles (u := 0.585791346) (v := 0.46128191) hm h he <;>
    (try rw [chord,sqrt_le_iff]) <;> norm_num [true_and]

theorem complexOddB (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.88807 0.365 0.732 (41+2*24+2) 6 e) :
    M ≤ 329*e := by
  apply two_angles (u := 0.696371956) (v := 0.485478651) hm h he <;>
    (try rw [chord,sqrt_le_iff]) <;> norm_num [true_and]

theorem realRankU (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.886 0.353 0.726 (anchors 163.3) 163.3 e) :
    M ≤ 10565*e := by
  apply two_angles (u := 0.706465145) (v := 0.490514017) hm h he <;>
    (try rw [chord,sqrt_le_iff]) <;> norm_num [true_and,anchors]

theorem realRankB (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.886 0.184 0.635 (anchors 6.7) 6.7 e) :
    M ≤ 1488*e := by
  apply two_angles (u := 0.84131326) (v := 0.527261795) hm h he <;>
    (try rw [chord,sqrt_le_iff]) <;> norm_num [true_and,anchors]

theorem complexRankU (he : 0 ≤ e) (hm : Peak f M)
    (h : Third f 0.119 3177 150 e) : M ≤ 43679*e := by
  apply third (u := 0.966864865) hm h he <;> (try rw [chord,sqrt_le_iff]) <;> norm_num [true_and]

theorem complexRankB (he : 0 ≤ e) (hm : Peak f M)
    (h : Third f 0.072 371 6 e) : M ≤ 4278*e := by
  apply third (u := 0.978357808) hm h he <;> (try rw [chord,sqrt_le_iff]) <;> norm_num [true_and]

theorem realOddU (he : 0 ≤ e) (hm : Peak f M) (hn : Peak g N)
    (h : PlaneTest f 0.61803 0.377 41 163.3 e) (j : PlaneTest g 0.61803 0.377 24 163.3 e) :
    M+N ≤ 9333*e := by
  apply planes (u := 0.822273909) hm hn h j he <;> (try rw [chord,sqrt_le_iff]) <;> norm_num [true_and,weight]

theorem realOddB (he : 0 ≤ e) (hm : Peak f M) (hn : Peak g N)
    (h : PlaneTest f 0.61803 0.31 41 6.7 e) (j : PlaneTest g 0.61803 0.31 24 6.7 e) :
    M+N ≤ 574*e := by
  apply planes (u := 0.84434673) hm hn h j he <;> (try rw [chord,sqrt_le_iff]) <;> norm_num [true_and,weight]


/-- The two joins are evaluated for the same residual. -/
def PairPieces (p m e : ℝ) : Prop :=
  ∃ x y t s : ℝ, |p-x-t| ≤ e ∧ |s-p-y| ≤ e ∧ |t| ≤ 41*e ∧ |s| ≤ 41*e ∧ |(x-y)/2| ≤ m

def FullPieces (p m e : ℝ) : Prop :=
  ∃ x y t s : ℝ, |p-x-t| ≤ e ∧ |s-t-y| ≤ e ∧ |x| ≤ m ∧ |y| ≤ m ∧ |s| ≤ 41*e

theorem pair_bound {p : ℝ} (pieces : PairPieces p M e) : |p| ≤ M+42*e := by
  obtain ⟨x,y,t,s,a,b,c,d,l⟩ := pieces
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp a,abs_le.mp b,abs_le.mp c,abs_le.mp d,abs_le.mp l]

theorem full_bound {p : ℝ} (pieces : FullPieces p M e) : |p| ≤ 2*M+43*e := by
  obtain ⟨x,y,t,s,a,b,c,d,l⟩ := pieces
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp a,abs_le.mp b,abs_le.mp c,abs_le.mp d,abs_le.mp l]

theorem real_split {x y z t i j : ℝ}
    (eq : 4*i = x-y+(z-t)) (eq' : 4*j = x-y-(z-t))
    (hi : |i| ≤ M) (hj : |j| ≤ N) : |(x-y)/2| ≤ M+N := by
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hi,abs_le.mp hj]

theorem sign_glue {x y a b c d : ℝ}
    (hx : |x-a-b| ≤ e) (hy : |y-c-d| ≤ e) (first : a = c) (second : b = d) :
    |x-y| ≤ 2*e := by
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hx,abs_le.mp hy]

theorem gluing_three {x y z p q A B C : ℝ}
    (hx : |x| ≤ A*e) (hy : |y| ≤ B*e) (hz : |z| ≤ C*e)
    (hj : |p-x-y| ≤ e) (hk : |q-p-z| ≤ e) : |q| ≤ (A+B+C+2)*e := by
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hx,abs_le.mp hy,abs_le.mp hz,abs_le.mp hj,abs_le.mp hk]

theorem equal_pair {x y t : ℝ} (hs : |(x-y)/2| ≤ 24*e) (ht : |t| ≤ 41*e)
    (hj : |t-x-y| ≤ e) : |x| ≤ (24+(41+1)/2)*e := by
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hs,abs_le.mp ht,abs_le.mp hj]

theorem complexC2U {p : ℝ} (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.88807 0.525 0.85 (41+2*24+2) 150 e)
    (pieces : PairPieces p M e) : |p| ≤ 3177*e := by
  linarith [pair_bound pieces,complexOddU he hm h]

theorem complexC3U {p : ℝ} (he : 0 ≤ e) (hm : Peak f M)
    (h : Third f 0.119 3177 150 e)
    (pieces : FullPieces p M e) : |p| ≤ 87401*e := by
  linarith [full_bound pieces,complexRankU he hm h]

theorem complexC2B {p : ℝ} (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.88807 0.365 0.732 (41+2*24+2) 6 e)
    (pieces : PairPieces p M e) : |p| ≤ 371*e := by
  linarith [pair_bound pieces,complexOddB he hm h]

theorem complexC3B {p : ℝ} (he : 0 ≤ e) (hm : Peak f M)
    (h : Third f 0.072 371 6 e)
    (pieces : FullPieces p M e) : |p| ≤ 8599*e := by
  linarith [full_bound pieces,complexRankB he hm h]

theorem realC2U {p : ℝ} (he : 0 ≤ e) (hm : Peak f M) (hn : Peak g N)
    (h : PlaneTest f 0.61803 0.377 41 163.3 e) (j : PlaneTest g 0.61803 0.377 24 163.3 e)
    (pieces : PairPieces p (M+N) e) : |p| ≤ 9375*e := by
  linarith [pair_bound pieces,realOddU he hm hn h j]

theorem realC3U {p : ℝ} (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.886 0.353 0.726 (anchors 163.3) 163.3 e)
    (pieces : FullPieces p M e) : |p| ≤ 21173*e := by
  linarith [full_bound pieces,realRankU he hm h]

theorem realC2B {p : ℝ} (he : 0 ≤ e) (hm : Peak f M) (hn : Peak g N)
    (h : PlaneTest f 0.61803 0.31 41 6.7 e) (j : PlaneTest g 0.61803 0.31 24 6.7 e)
    (pieces : PairPieces p (M+N) e) : |p| ≤ 616*e := by
  linarith [pair_bound pieces,realOddB he hm hn h j]

theorem realC3B {p : ℝ} (he : 0 ≤ e) (hm : Peak f M)
    (h : TwoAngles f 0.886 0.184 0.635 (anchors 6.7) 6.7 e)
    (pieces : FullPieces p M e) : |p| ≤ 3019*e := by
  linarith [full_bound pieces,realRankB he hm h]



section Transport
variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
    {A : X → E} {h : X → ℝ}

theorem odd_relation (s : Relation (I := I) A f H) (t : Relation (I := I) A g H) :
    Relation (I := I) A (fun x => (f x - g x)/2) H := by
  intro x c hx
  have hs := s x c hx
  have ht := t x c hx
  simp only [← mul_div_assoc,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hs,abs_le.mp ht]

theorem sign_average (F : Fin 8 → X → ℝ) (s : ∀ j, Relation (I := I) A (F j) H) :
    Relation (I := I) A (fun x => (∑ j, F j x)/8) H := by
  intro x c hx
  simp only [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => s j x c hx)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by rw [← Finset.mul_sum]; ring)

theorem bloch_relation {Y : Type*} {P : Y → E} {m : Y → ℝ}
    (s : Relation (I := I ⊕ I) P m (H*e)) (plus minus : X → Y)
    (diff : ∀ x, P (plus x) - P (minus x) = A x) :
    Relation (I := I) A (fun x => (m (plus x)-m (minus x))/2) (H*e) := by
  intro x c hx
  have eq := s (Sum.elim (plus ∘ x) (minus ∘ x)) (Sum.elim c (fun i => -c i)) (by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,neg_smul,Finset.sum_neg_distrib,
      ← sub_eq_add_neg,← Finset.sum_sub_distrib,← smul_sub,diff]
    exact hx)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at eq
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,neg_mul,Finset.sum_neg_distrib,
    abs_neg] at eq
  simp only [← mul_div_assoc,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp eq]

theorem spectral_step {x z p q : X} {l r : ℝ}
    (s : Relation (I := Fin 4) A f (H*e)) (hb : 0 ≤ b)
    (eq : A x - b • A z - l • A p - r • A q = 0)
    (hl : 0 ≤ l) (hr : r ≤ 0) (ht : l+r = 1-b) (hp : l*r = -b*((1-a)/2)) :
    Step f x z b (chord a b) H e :=
  step_of_relation s hb eq (spectral_cost hl hr ht hp)

theorem direction_step {x z p : X}
    (s : Relation (I := Fin 4) A f (H*e)) (hb : 0 ≤ b)
    (eq : A x = b • A z + chord a b • A p) :
    Step f x z b (chord a b) H e := by
  apply step_of_relation (p := p) (q := p) (l := chord a b) (r := 0) s hb
  · rw [eq,add_sub_cancel_left,sub_self,zero_smul,sub_zero]
  · rw [abs_zero,add_zero,chord,abs_of_nonneg (sqrt_nonneg _)]

theorem mirror_relation {z z' r y : X}
    (s : Relation (I := Fin 4) A f (H*e)) (lo : 0 ≤ weight c) (hi : weight c ≤ 1)
    (eq : (1/2:ℝ) • A z + (1/2:ℝ) • A z' =
      weight c • A r + (1-weight c) • A y) :
    |(f z+f z')/2-weight c*f r-(1-weight c)*f y| ≤ 2*H*e := by
  have h := s ![z,z',r,y] ![1/2,1/2,-weight c,-(1-weight c)] (by
    simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero,neg_smul]
    rw [← add_assoc,eq,← neg_add,add_neg_cancel])
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,neg_mul,abs_neg,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi),
    abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp h]

end Transport


section Angles

open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x r y z n : V}

/-- Common perpendicular construction, with the endpoint on the bisector allowed. -/
theorem bridge (hx : ⟪x,x⟫ = 1) (hr : ⟪r,r⟫ = 1) (hn : ⟪n,n⟫ = 1)
    (hxn : ⟪x,n⟫ = 0) (hrn : ⟪r,n⟫ = 0)
    (ht : -1 < ⟪x,r⟫) (ha : 2*a^2-1 ≤ ⟪x,r⟫) :
    ∃ z : V, ⟪z,z⟫ = 1 ∧ ⟪x,z⟫ = a ∧ ⟪z,r⟫ = a := by
  let t := ⟪x,r⟫
  have pos : 0 < 1+t := by unfold t; linarith
  let k := a/(1+t)
  let q := 1-2*a^2/(1+t)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by unfold t; linarith))
  have rev := real_inner_comm x r
  have nx : ⟪n,x⟫ = 0 := (real_inner_comm x n).trans hxn
  have nr : ⟪n,r⟫ = 0 := (real_inner_comm r n).trans hrn
  have h₁ : k*(1+t) = a := div_mul_cancel₀ _ pos.ne'
  have h₂ : k*(k*(1+t+(t+1))) + √q*√q = 1 := by
    rw [mul_self_sqrt hq]
    unfold k q
    field_simp
    ring
  refine ⟨k • (x+r) + √q • n,?_,?_,?_⟩ <;>
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hx,hr,hn,hxn,hrn,nx,nr,rev,zero_add,add_zero,mul_zero,mul_one] <;>
    unfold t at h₁ h₂ <;> linarith

theorem chord_pos (ha : a < 1) (hb : 0 < b) : 0 < chord a b := by
  apply sqrt_pos_of_pos
  nlinarith [sq_nonneg (1-b)]

theorem residual_direction (hx : ⟪x,x⟫ = 1) (hz : ⟪z,z⟫ = 1)
    (hxz : ⟪x,z⟫ = a) (ha : a < 1) (hb : 0 < b) :
    ∃ y : V, ⟪y,y⟫ = 1 ∧ x = b • z + chord a b • y := by
  have hp := chord_pos ha hb
  have hq : ⟪x-b • z,x-b • z⟫ = (chord a b)^2 := by
    rw [chord,sq_sqrt (by nlinarith [sq_nonneg (1-b)])]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm x z,hx,hz,hxz]
    ring
  refine ⟨(chord a b)⁻¹ • (x-b • z),?_,?_⟩
  · rw [real_inner_smul_left,real_inner_smul_right,hq]
    field_simp
    exact pow_two _
  · rw [smul_inv_smul₀ hp.ne',add_sub_cancel]

theorem projected_direction (hy : ⟪y,y⟫ = 1) (hn : ⟪n,n⟫ = 1)
    (hyn : ⟪y,n⟫ = 0) (hxn : ⟪x,n⟫ = 0)
    (ha : 0 < a) (hxy : a ≤ ⟪x,y⟫) :
    ∃ u v : ℝ, ⟪u • y + v • n,u • y + v • n⟫ = 1 ∧ ⟪x,u • y + v • n⟫ = a := by
  have pos := ha.trans_le hxy
  let u := a/⟪x,y⟫
  have hu : 0 ≤ u := div_nonneg ha.le pos.le
  have hu' : u ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have h : 0 ≤ 1-u^2 := by nlinarith
  have ny := (real_inner_comm y n).trans hyn
  refine ⟨u,√(1-u^2),?_,?_⟩
  · simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hy,hn,hyn,ny,mul_zero,mul_one,add_zero,zero_add,mul_self_sqrt h]
    ring
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hxn,mul_zero,add_zero]
    exact div_mul_cancel₀ _ pos.ne'

end Angles

theorem peak_exists [Nonempty X] {B : ℝ} (hb : ∀ x, |f x| ≤ B) : ∃ M, Peak f M :=
  ⟨_,isLUB_csSup (Set.range_nonempty _) ⟨B,Set.forall_mem_range.mpr hb⟩⟩

end EMG.SharpField
