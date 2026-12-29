import EffectiveMackeyGleason.Poles
import EffectiveMackeyGleason.Radial

noncomputable section
namespace EMG.RealSlice
open Constants Poles Real

def kernel (t : ℝ) := 15/2*t - 3/2

def Moments (f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ a b c d e : ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ a+b*t+c*t^2+d*kernel t*f t+e*t*kernel t) →
    0 ≤ a+b/3+c/5+d*y+e

variable {R B : ℝ}

theorem reproduce {f : ℝ → ℝ} {y : ℝ} (m : Moments f y) (hr : 0 ≤ R)
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1, |f t - ((1-t)*f 0+t*f 1)| ≤ 4*R) :
    |y-f 1| ≤ 10*R := by
  have side (s : ℝ) (hs : |s| = 1) : s*(y-f 1) ≤ 10*R := by
    have test := m (25/4*R-3/2*s*f 0) (-45/2*R+15/2*s*f 0)
      (225/4*R) (-s) (s*(f 1-f 0)) (by
        intro t ht
        have k := mul_le_mul_of_nonneg_left (bound t ht) (abs_nonneg (s*kernel t))
        rw [← abs_mul,abs_mul s,hs,one_mul] at k
        have sq : 0 ≤ R*(|kernel t|-2)^2 := by positivity
        rw [sub_sq,sq_abs] at sq
        have z := (le_abs_self _).trans k
        unfold kernel at z sq ⊢
        linarith only [z,sq])
    linarith only [test]
  exact abs_le.mpr ⟨by linarith [side (-1) (by norm_num)],by linarith [side 1 (by simp)]⟩

variable {X : Type*} [MetricSpace X] {P : Plane X} {f : X → ℝ}

/-- The weighted integral is tested on constants and squared overlaps.
The radial moment condition uses only continuous data. -/
structure Averages (P : Plane X) (f : X → ℝ) (R : ℝ) where
  weighted : (X → ℝ) →ₗ[ℝ] ℝ
  meanBound : |3*weighted (fun _ => 1)| ≤ R
  radial : X → ℝ → ℝ
  pole : ∀ x, radial x 1 = f x
  bounded : ∀ x, ∃ b, ∀ t ∈ Set.Icc (0:ℝ) 1, |radial x t| ≤ b
  triple : ∀ x, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
    |radial x a + radial x b + radial x c| ≤ R
  moments : ∀ x, Moments (radial x) (weighted (fun z => kernel (P.L x z)))

def Integration (P : Plane X) : Prop :=
  ∀ f R, Continuous f → Bound P f R → Nonempty (Averages P f R)

def Secant (P : Plane X) (x y : X) (d : ℝ) : Prop :=
  ∃ u v : X, ∃ c : ℝ, |c| ≤ d ∧ ∀ z, P.L x z - P.L y z = c*(P.L u z - P.L v z)

theorem secant_identity {t : ℝ} (i : t ∈ Set.Icc (0:ℝ) 1) (r s : ℝ) :
    let c := √(1-t)
    let a := (1+c)/2
    let b := (1-c)/2
    r^2 - (√t*r+c*s)^2 = c*((√a*r-√b*s)^2-(√b*r+√a*s)^2) := by
  intro c a b
  have hc : c^2 = 1-t := sq_sqrt (sub_nonneg.mpr i.2)
  have ha : 0 ≤ a := by unfold a c; positivity
  have hb : 0 ≤ b := by unfold b; nlinarith [i.1]
  have h : √a * √b = √t/2 := by
    rw [← sqrt_mul ha,show a*b = t/4 by unfold a b; linarith,sqrt_div i.1]
    rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have e : (√a*r-√b*s)^2-(√b*r+√a*s)^2 =
      (a-b)*(r^2-s^2)-2*√t*r*s := by
    linarith only [congrArg (fun z : ℝ => z*(r^2-s^2)) (sq_sqrt ha),
      congrArg (fun z : ℝ => z*(r^2-s^2)) (sq_sqrt hb),
      congrArg (fun z : ℝ => z*r*s) h]
  rw [e,show a-b = c by unfold a b; ring,add_sq,mul_pow,mul_pow,sq_sqrt i.1,hc]
  linarith only [congrArg (fun z : ℝ => z*(r^2-s^2)) hc]

theorem secant (P : Plane X) (x y : X) {δ : ℝ} (hd : √(1-P.L x y) ≤ δ) :
    Secant P x y δ := by
  let c := √(1-P.L x y)
  let a := (1+c)/2
  let b := (1-c)/2
  have hc : c ≤ 1 := (sqrt_le_left (by norm_num)).mpr (by linarith [(P.range x y).1])
  have h := show 0 ≤ c by unfold c; positivity
  have ha : a ∈ Set.Icc (0:ℝ) 1 := by unfold a; constructor <;> linarith
  have hb : b ∈ Set.Icc (0:ℝ) 1 := by unfold b; constructor <;> linarith
  refine ⟨P.pol x y a π,P.pol x y b 0,c,by rwa [abs_of_nonneg h],?_⟩
  intro z
  obtain ⟨θ,_,e⟩ := P.cover x y z
  have k (t α : ℝ) (i : t ∈ Set.Icc (0:ℝ) 1) :
      P.L (P.pol x y t α) z =
        (√t * √(P.L x z) + √(1-t) * √(1-P.L x z) * cos (θ-α))^2 := by
    exact (congrArg (P.L (P.pol x y t α)) e.symm).trans (P.law _ _ _ _ _ _ i (P.range _ _))
  have l := k _ 0 (P.range x y)
  rw [P.start] at l
  rw [l,k _ _ ha,k _ _ hb,cos_sub_pi,sub_zero,
    show 1-a = b by unfold a b; ring,show 1-b = a by unfold a b; ring]
  simpa only [a,b,c,sq_sqrt (P.range x z).1,mul_assoc,mul_neg,sub_eq_add_neg] using
    secant_identity (P.range x y) (√(P.L x z)) (√(1-P.L x z)*cos θ)

structure Form (P : Plane X) (q : X → ℝ) : Prop where
  trace : ∀ x y z, Frame P.L x y z → q x + q y + q z = 0
  linear : ∀ x y u v c, (∀ z, P.L x z - P.L y z = c*(P.L u z - P.L v z)) →
    q x - q y = c*(q u - q v)

theorem continuous_fit (a : Averages P f R) (hr : 0 ≤ R) :
    ∃ q, Form P q ∧ ∀ x, |f x - q x| ≤ 11*R := by
  let w := a.weighted
  let one : X → ℝ := fun _ => 1
  let k := fun x z => kernel (P.L x z)
  refine ⟨fun x => w (k x) - w one,⟨?_,?_⟩,?_⟩
  · intro x y z b
    have e : k x + k y + k z = (3:ℝ) • one := by
      funext p
      simp only [Pi.add_apply,k,kernel,Pi.smul_apply,smul_eq_mul,one]
      linarith [P.parseval b p,P.symm x p,P.symm y p,P.symm z p]
    have h := congrArg w e
    rw [map_add,map_add,map_smul,smul_eq_mul] at h
    linarith
  · intro x y u v c e
    have i : k x - k y = c • (k u - k v) := by
      funext p
      simp only [Pi.sub_apply,k,kernel,Pi.smul_apply,smul_eq_mul]
      linarith [e p]
    have h := congrArg w i
    rw [map_sub,map_smul,map_sub,smul_eq_mul] at h
    linarith
  · intro x
    obtain ⟨b,hb⟩ := a.bounded x
    have h := reproduce (a.moments x) hr (fun _ ht => by
      obtain ⟨i,j⟩ := radial_affine hr hb (a.triple x) ht
      exact i.trans j)
    rw [a.pole] at h
    change |w (k x) - f x| ≤ _ at h
    have m : |3*w one| ≤ R := a.meanBound
    simp only [abs_le] at h m ⊢
    constructor <;> linarith

def fee (B R : ℝ) := 15000*√(B*R) + 25000*R

variable [CompactSpace X] [Nonempty X]

theorem fit (avg : Integration P) (hr : 0 < R)
    (hb : ∀ x, |f x| ≤ B) (hf : Bound P f R) :
    ∃ q, Form P q ∧ ∀ x, |f x - q x| ≤ fee B R := by
  let M := sSup (Set.range f)
  have ne := Set.range_nonempty f
  have ub : B ∈ upperBounds (Set.range f) := by
    rintro _ ⟨x,rfl⟩
    exact le_of_abs_le (hb x)
  have upper (x) : f x ≤ M := le_csSup ⟨B,ub⟩ (Set.mem_range_self x)
  have mb : M ≤ B := csSup_le ne ub
  have zero (small : 2*M+R ≤ 25000*R) :
      ∃ q, Form P q ∧ ∀ x, |f x - q x| ≤ fee B R := by
    refine ⟨fun _ => 0,⟨by intros; ring,by intros; ring⟩,?_⟩
    intro x
    obtain ⟨e,y,_,b,_⟩ := meridian P x x
    dsimp only [fee]
    have i := (abs_le.mp (hf _ _ _ b)).1
    exact abs_le.mpr ⟨by linarith [upper e,upper y,sqrt_nonneg (B*R)],
      by linarith [upper x,sqrt_nonneg (B*R)]⟩
  by_cases hm : 0 < M
  · rcases le_or_gt (poleScale M R) (1/16) with hu|hu
    · obtain ⟨_,⟨p,rfl⟩,hp⟩ := exists_lt_of_lt_csSup ne (show M-R < M by linarith)
      have hg : 0 < poleScale M R := by unfold poleScale; positivity
      let A := poleA M (poleScale M R) R
      have ha : 0 ≤ A := by unfold A poleA; positivity
      obtain ⟨g,c,b,k⟩ := smooth hf hm.le hr.le hg hu upper hp.le (hm.le.trans mb) hb
      obtain ⟨q,i,j⟩ := continuous_fit (avg _ _ c b).some (show 0 ≤ R+3*A by positivity)
      refine ⟨q,i,fun x => (abs_sub_le _ (g x) _).trans ((add_le_add (k x) (j x)).trans ?_)⟩
      rw [pole_borel]
      exact pole_optimized hm hr mb
    · exact zero (pole_large hm hr.le hu).2
  · exact zero (by linarith)


theorem endpoint {a : ℝ} {S : Set ℝ} (closed : IsClosed S)
    (h : ∀ t, a < t → t ∈ S) : a ∈ S := by
  apply closed.closure_subset_iff.mpr (show Set.Ioi a ⊆ S from fun t ht => h t ht)
  rw [closure_Ioi]
  exact Set.left_mem_Ici

theorem distance (avg : Integration P) (hr : 0 ≤ R)
    (hb : ∀ x, |f x| ≤ B) (hf : Bound P f R) :
    ∃ D : ℝ, 0 ≤ D ∧ D ≤ fee D R ∧ ∀ d > D, ∃ q, Form P q ∧ ∀ x, |f x - q x| ≤ d := by
  let S := {d : ℝ | ∃ q, Form P q ∧ ∀ x, |f x - q x| ≤ d}
  have ne : S.Nonempty := ⟨B,fun _ => 0,⟨by intros; ring,by intros; ring⟩,by simpa⟩
  have lo : 0 ∈ lowerBounds S := by
    rintro d ⟨q,_,h⟩
    exact (abs_nonneg _).trans (h (Classical.arbitrary X))
  let D := sInf S
  have approx (d : ℝ) (hd : D < d) : d ∈ S := by
    obtain ⟨_,⟨q,i,j⟩,lt⟩ := exists_lt_of_csInf_lt ne hd
    exact ⟨q,i,fun x => (j x).trans lt.le⟩
  refine ⟨D,le_csInf ne lo,?_,approx⟩
  refine endpoint (S := {d | D ≤ fee d R}) (isClosed_le continuous_const
    (by unfold fee; fun_prop)) ?_
  intro d hd
  obtain ⟨q,i,j⟩ := approx d hd
  refine endpoint (S := {r | D ≤ fee d r}) (isClosed_le continuous_const
    (by unfold fee; fun_prop)) ?_
  intro r h
  have residual : Bound P (fun x => f x - q x) r := by
    intro x y z b
    dsimp
    rw [show f x-q x+(f y-q y)+(f z-q z) = f x+f y+f z-(q x+q y+q z) by ring,
      i.trace _ _ _ b,sub_zero]
    exact (hf x y z b).trans h.le
  obtain ⟨u,k,l⟩ := fit avg (hr.trans_lt h) j residual
  apply csInf_le (s := S) ⟨0,lo⟩
  refine ⟨fun x => q x + u x,⟨?_,?_⟩,?_⟩
  · intro x y z b
    dsimp
    linarith [i.trace _ _ _ b,k.trace _ _ _ b]
  · intro x y v w c e
    dsimp
    linarith [i.linear _ _ _ _ _ e,k.linear _ _ _ _ _ e]
  · intro x
    dsimp
    rw [← sub_sub]
    exact l x

theorem split_pair {x y d l : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ l)
    (h : |x-y| ≤ l+2*d) : ∃ a b, |x-a| ≤ d ∧ |y-b| ≤ d ∧ |a-b| ≤ l := by
  rw [abs_le] at h
  by_cases i : x-y > 2*d
  · refine ⟨x-d,y+d,?_⟩
    simp only [abs_le]
    constructor <;> [constructor; constructor <;> constructor] <;> linarith
  by_cases j : y-x > 2*d
  · refine ⟨x+d,y-d,?_⟩
    simp only [abs_le]
    constructor <;> [constructor; constructor <;> constructor] <;> linarith
  refine ⟨(x+y)/2,(x+y)/2,?_⟩
  simp only [abs_le]
  constructor <;> [constructor; constructor <;> constructor] <;> linarith

theorem pair (avg : Integration P) (hr : 0 ≤ R)
    (hb : ∀ x, |f x| ≤ B) (hf : Bound P f R) {x y : X} {δ : ℝ}
    (sec : Secant P x y δ) :
    ∃ a b d : ℝ, |f x-a| ≤ d ∧ |f y-b| ≤ d ∧ |a-b| ≤ 2*(B+d)*δ ∧ d ≤ fee d R := by
  obtain ⟨D,hd,e,approx⟩ := distance avg hr hb hf
  obtain ⟨u,v,c,hc,key⟩ := sec
  have hB := (abs_nonneg _).trans (hb x)
  have hδ := (abs_nonneg _).trans hc
  have est : |f x-f y| ≤ 2*(B+D)*δ+2*D := by
    refine endpoint (S := {d | |f x-f y| ≤ 2*(B+d)*δ+2*d})
      (isClosed_le continuous_const (by fun_prop)) ?_
    intro d lt
    obtain ⟨q,i,j⟩ := approx d lt
    have up (z) : |q z| ≤ B+d := by
      have a := abs_le.mp (hb z)
      have b := abs_le.mp (j z)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have k : |q x-q y| ≤ δ*((B+d)+(B+d)) := by
      rw [i.linear _ _ _ _ _ key,abs_mul]
      exact mul_le_mul hc ((abs_sub _ _).trans (add_le_add (up u) (up v)))
        (abs_nonneg _) hδ
    have a := abs_le.mp (j x)
    have b := abs_le.mp (j y)
    rw [abs_le] at k
    change |f x-f y| ≤ 2*(B+d)*δ+2*d
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨a,b,h,k,l⟩ := split_pair hd (by positivity) est
  exact ⟨a,b,D,h,k,l,e⟩

variable {T : Type*} [AddCommGroup T] [Module ℝ T] {M : Fields.Model T}
  [PseudoMetricSpace {x // M.ray x}]

def Charts (M : Fields.Model T) [PseudoMetricSpace {x // M.ray x}] (P : Plane X) :=
  ∀ x y : {x // M.ray x}, ∃ (ι : X → T) (u v : X),
    ι u = x.val ∧ ι v = y.val ∧ (∀ z, M.ray (ι z)) ∧
    (∀ a b c, Frame P.L a b c → M.frame (ι a) (ι b) (ι c)) ∧ √(1-P.L u v) ≤ dist x y

theorem realSlices (charts : Charts M P) (avg : Integration P) {g : T → ℝ}
    (hr : 0 ≤ R) (hb : ∀ x, M.ray x → |g x| ≤ B) (hf : Radial.FrameBound M g R) :
    Radial.RealSlices M g B R := by
  intro x y
  obtain ⟨ι,u,v,i,j,ray,fr,sec⟩ := charts x y
  have h := pair avg hr (f := fun z => g (ι z)) (fun z => hb _ (ray z))
    (fun a b c k => hf _ _ _ (fr a b c k)) (secant P u v sec)
  simpa only [i,j,fee] using h

theorem unrestricted (charts : Charts M P) (avg : Integration P) {g : T → ℝ}
    (hr : 0 ≤ R) (hb : ∀ x, M.ray x → |g x| ≤ B) (hf : Radial.FrameBound M g R)
    (haar : ∀ (f : T → ℝ) (b r : ℝ), Continuous (fun x : {x // M.ray x} => f x) →
      (∀ x, M.ray x → |f x| ≤ b) → Radial.FrameBound M f r →
      Nonempty (Radial.Averages M f b r)) :
    ∃ q : T →ₗ[ℝ] ℝ, ∀ x, M.ray x → |g x - q x| ≤ G₁*R :=
  Radial.unrestricted_estimate hr ((abs_nonneg _).trans (hb _ (M.ref_mem 0))) hb hf
    (Radial.comparisons hr (realSlices charts avg hr hb hf)) haar

end EMG.RealSlice
