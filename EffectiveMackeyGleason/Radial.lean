import EffectiveMackeyGleason.Fields

noncomputable section
namespace EMG.Radial
open Constants Fields
variable {T : Type*} [AddCommGroup T] [Module ℝ T] {M : Model T}
  {g : T → ℝ} {B R : ℝ}

def kernel (t : ℝ) := 1 + 12 * (t - 1/3)

/-- An integral restricted to the five functions actually tested. This is
positivity of the moment functional, not an error estimate. -/
def Moments (f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ a b c d e : ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ a+b*t+c*t^2+d*kernel t*f t+e*t*kernel t) →
    0 ≤ a+b/3+c/6+d*y+e

theorem reproduce {f : ℝ → ℝ} {y : ℝ} (m : Moments f y) (hr : 0 ≤ R)
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1, |f t - ((1-t)*f 0+t*f 1)| ≤ 4*R) :
    |y - f 1| ≤ 12*R := by
  have side (s : ℝ) (hs : s^2 = 1) : s*(y - f 1) ≤ 12*R := by
    have pos (a : ℝ) : 2*a*s*(y - f 1) ≤ 9*a^2 + 16*R^2 := by
      have test := m (9*a^2+16*R^2-6*a*s*f 0) (-72*a^2+24*a*s*f 0)
        (144*a^2) (-2*a*s) (2*a*s*(f 1-f 0)) (by
          intro t ht
          let v := f t - ((1-t)*f 0+t*f 1)
          have q : v^2 ≤ (4*R)^2 := sq_le_sq.mpr ((bound t ht).trans (le_abs_self _))
          have z := sq_nonneg (a*kernel t - s*v)
          have eq : (s*v)^2 = v^2 := by rw [mul_pow,hs,one_mul]
          rw [sub_sq,eq] at z
          unfold kernel at z ⊢
          unfold v at z q
          linarith only [z,q])
      linarith only [test]
    rcases hr.eq_or_lt with h|h
    · subst R
      have p := pos (s*(y-f 1)/9)
      nlinarith only [p,sq_nonneg (s*(y-f 1))]
    · apply le_of_mul_le_mul_left _ h
      linarith only [pos (4*R/3)]
  exact abs_le.mpr ⟨by linarith [side (-1) (by norm_num)], by linarith [side 1 (by norm_num)]⟩

def FrameBound (M : Model T) (g : T → ℝ) (R : ℝ) :=
  ∀ x y z, M.frame x y z → |g x + g y + g z| ≤ R

/-- Stabilizer averages and the quadratic kernel integral. The trace term is
a single number, shared across all poles. -/
structure Averages (M : Model T) (g : T → ℝ) (B R : ℝ) where
  quadratic : T →ₗ[ℝ] ℝ
  mean : ℝ
  meanBound : |3*mean| ≤ R
  radial : T → ℝ → ℝ
  pole : ∀ x, M.ray x → radial x 1 = g x
  bounded : ∀ x, M.ray x → ∀ t ∈ Set.Icc (0:ℝ) 1, |radial x t| ≤ B
  triple : ∀ x, M.ray x → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
    |radial x a + radial x b + radial x c| ≤ R
  moments : ∀ x, M.ray x → Moments (radial x) (quadratic x)

theorem borel_estimate (a : Averages M g B R) (hr : 0 ≤ R) :
    ∃ q : T →ₗ[ℝ] ℝ, ∀ x, M.ray x → |g x - q x| ≤ G₀*R := by
  refine ⟨a.quadratic - a.mean • M.tr, ?_⟩
  intro x hx
  have h := reproduce (a.moments x hx) hr (fun t ht => by
    obtain ⟨e,k⟩ := radial_affine hr (a.bounded x hx) (a.triple x hx) ht
    exact e.trans k)
  rw [a.pole x hx] at h
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,M.trace_one x hx,smul_eq_mul,mul_one]
  have n := abs_le.mp a.meanBound
  have b := abs_le.mp h
  unfold G₀
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Input from real slices through two complex rays. -/
def Comparisons (M : Model T) [PseudoMetricSpace {x // M.ray x}]
    (g : T → ℝ) (B R : ℝ) := ∀ x y : {x // M.ray x}, ∃ a b : ℝ,
  |g x-a| ≤ A₃*R ∧ |g y-b| ≤ A₃*R ∧ |a-b| ≤ 2*(B+A₃*R)*dist x y

theorem unrestricted_estimate [PseudoMetricSpace {x // M.ray x}]
    (hr : 0 ≤ R) (hb : 0 ≤ B) (bounded : ∀ x, M.ray x → |g x| ≤ B)
    (hf : FrameBound M g R) (pairs : Comparisons M g B R)
    (haar : ∀ (f : T → ℝ) (b r : ℝ), Continuous (fun x : {x // M.ray x} => f x) →
      (∀ x, M.ray x → |f x| ≤ b) → FrameBound M f r → Nonempty (Averages M f b r)) :
    ∃ q : T →ₗ[ℝ] ℝ, ∀ x, M.ray x → |g x - q x| ≤ G₁*R := by
  classical
  let L := 2*(B+A₃*R)
  let A := 4*A₃*R
  have ha : 0 ≤ A₃*R := by unfold A₃; positivity
  have hA : 0 ≤ A := by unfold A; linarith
  have hL : 0 ≤ L := by unfold L; linarith
  let h := fun x : {x // M.ray x} => g x
  have move (x y : {x // M.ray x}) : h x - h y ≤ L*dist x y+A := by
    obtain ⟨a,b,i,j,k⟩ := pairs x y
    simp only [abs_le] at i j k
    unfold h L A
    linarith
  obtain ⟨e,c⟩ := envelope_spec hL move
  let f := fun x => if hx : M.ray x then envelope h L ⟨x,hx⟩ else 0
  have near (x : T) (hx : M.ray x) : g x - A ≤ f x ∧ f x ≤ g x := by
    simpa only [f,dif_pos hx] using e ⟨x,hx⟩
  have ct : Continuous (fun x : {x // M.ray x} => f x) := by
    simpa only [f,dif_pos (Subtype.property _), Subtype.coe_eta] using c
  have b (x) (hx : M.ray x) : |f x| ≤ B+A := by
    have u := near x hx
    have v := abs_le.mp (bounded x hx)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have fr : FrameBound M f (R+3*A) := by
    intro x y z hz
    obtain ⟨u,v,w,_⟩ := M.basis _ _ _ hz
    exact envelope_frame (hf x y z hz) (near x u) (near y v) (near z w)
  obtain ⟨q,k⟩ := borel_estimate (haar f _ _ ct b fr).some (by positivity)
  refine ⟨q,fun x hx => ?_⟩
  rw [← complex_slice]
  have u : |g x - f x| ≤ A := by
    have v := near x hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact (abs_sub_le _ (f x) _).trans (add_le_add u (k x hx))

/-- A best real-slice residual before the last numerical absorption. -/
def RealSlices (M : Model T) [PseudoMetricSpace {x // M.ray x}]
    (g : T → ℝ) (B R : ℝ) := ∀ x y : {x // M.ray x}, ∃ a b d : ℝ,
  |g x-a| ≤ d ∧ |g y-b| ≤ d ∧ |a-b| ≤ 2*(B+d)*dist x y ∧
  d ≤ 15000*Real.sqrt (d*R) + 25000*R

theorem comparisons [PseudoMetricSpace {x // M.ray x}] (hr : 0 ≤ R)
    (h : RealSlices M g B R) : Comparisons M g B R := by
  intro x y
  obtain ⟨a,b,d,i,j,k,t⟩ := h x y
  have e := real_bootstrap ((abs_nonneg _).trans i) hr t
  exact ⟨a,b,i.trans e,j.trans e,k.trans (mul_le_mul_of_nonneg_right
    (by linarith) dist_nonneg)⟩

def RayInputs (M : Model T) (g : T → ℝ) (B R G : ℝ) : Prop :=
  (G = G₀ ∧ Nonempty (Averages M g B R)) ∨
  (G = G₁ ∧ ∃ _ : PseudoMetricSpace {x // M.ray x}, RealSlices M g B R ∧
    ∀ (f : T → ℝ) (b r : ℝ), Continuous (fun x : {x // M.ray x} => f x) →
      (∀ x, M.ray x → |f x| ≤ b) → FrameBound M f r → Nonempty (Averages M f b r))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {S : Spectrum W} {f : W → ℝ} {G : ℝ}

def SliceData (S : Spectrum W) (M : Model T) (f : W → ℝ) (G : ℝ) : Prop :=
  ∀ (ψ : W →L[ℝ] ℝ) (L : Copy S M) (u b e : ℝ), 0 ≤ e →
    let h := fun x => residual f ψ (L.incl x) - u
    (∀ x, M.ray x → |h x| ≤ b) → FrameBound M h e → RayInputs M h b e G

theorem residual_fit (data : SliceData S M f G) : ResidualFit S M f G := by
  intro ψ L u b e he h bound frames
  rcases data ψ L u b e he bound frames with ⟨rfl,⟨a⟩⟩ | ⟨rfl,metric,s,avg⟩
  · exact borel_estimate a he
  · exact unrestricted_estimate he ((abs_nonneg _).trans (bound _ (M.ref_mem 0))) bound
      frames (comparisons he s) avg

end EMG.Radial
