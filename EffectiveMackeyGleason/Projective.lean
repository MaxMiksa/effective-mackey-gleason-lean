import EffectiveMackeyGleason.BalancedAxes
import EffectiveMackeyGleason.UnitaryTransport
import EffectiveMackeyGleason.ComplexCharts
import EffectiveMackeyGleason.Invariant

noncomputable section
namespace EMG.Projective
open ComplexCharts RealPlane
open scoped InnerProductSpace

variable {T : Type*} [AddCommGroup T] [Module ℝ T] {M : Fields.Model T}
variable (C : Coordinates M)
abbrev Point (M : Fields.Model T) := {p // M.ray p}
def pt (x : Space) (hx : ‖x‖ = 1) : Point M := ⟨C.proj x,projected C x hx⟩

theorem lift_pt (a : Point M) : ∃ x, ∃ hx : ‖x‖ = 1, pt C x hx = a := by
  obtain ⟨x,hx,h⟩ := (C.ray _).mp a.property
  exact ⟨x,hx,Subtype.ext h⟩

variable [MetricSpace (Point M)] (P : Invariant.Space (Point M))
def Agreement := ∀ x y : Space, ∀ hx : ‖x‖ = 1, ∀ hy : ‖y‖ = 1,
    P.L (pt C x hx) (pt C y hy) = ‖⟪x,y⟫_ℂ‖^2

theorem realize_motion (h : Agreement C P) (g : Space ≃ₗᵢ[ℂ] Space) :
    ∃ e : Equiv.Perm (Point M), (∀ a b, P.L (e a) (e b) = P.L a b) ∧
      ∀ x hx, e (pt C x hx) = pt C (g x) ((g.norm_map _).trans hx) := by
  choose x hx k using lift_pt C
  let f := fun a => pt C (g (x a)) ((g.norm_map _).trans (hx a))
  have rule (a : Point M) (y : Space) (hy : ‖y‖ = 1) :
      P.L (f a) (pt C (g y) ((g.norm_map _).trans hy)) = P.L a (pt C y hy) := by
    unfold f
    rw [h,g.inner_map_map,← h (x a) y (hx a) hy,k]
  have act (y : Space) (hy : ‖y‖ = 1) :
      f (pt C y hy) = pt C (g y) ((g.norm_map _).trans hy) :=
    (P.unit _ _).mp ((rule _ y hy).trans ((P.unit _ _).mpr rfl))
  have iso (a b) : P.L (f a) (f b) = P.L a b := by
    obtain ⟨y,hy,rfl⟩ := lift_pt C b
    rw [act,rule]
  have inj : Function.Injective f := fun a b e =>
    (P.unit _ _).mp ((iso a b).symm.trans ((P.unit _ _).mpr e))
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨y,hy,rfl⟩ := lift_pt C a
    obtain ⟨z,rfl⟩ := g.surjective y
    exact ⟨pt C z ((g.norm_map z).symm.trans hy),act z _⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,iso,act⟩

theorem real_form (h : Agreement C P) (A : Axes) :
    ∃ z : Ray → Point M, ∀ a b, P.L (z a) (z b) = plane.L a b := by
  refine ⟨fun p => pt C (embed A (vector p)) (embed_unit A _ (vector_unit p)),?_⟩
  intro a b
  rw [h,embed_inner,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have t := overlap_project (vector_unit a) (vector_unit b)
  rw [vector_project,vector_project] at t
  exact t.symm

theorem incidence (h : Agreement C P) (a b c : Point M) (k : Poles.Frame P.L a b c) :
    M.frame a.val b.val c.val := by
  obtain ⟨x,hx,rfl⟩ := lift_pt C a
  obtain ⟨y,hy,rfl⟩ := lift_pt C b
  obtain ⟨z,hz,rfl⟩ := lift_pt C c
  unfold Agreement at h
  simp only [Poles.Frame,h,sq_eq_zero_iff,norm_eq_zero] at k
  exact C.frame _ _ _ hx hy hz k.1 k.2.1 k.2.2

theorem in_range (h : Agreement C P) (a b : Point M) : P.L a b ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨x,hx,rfl⟩ := lift_pt C a
  obtain ⟨y,hy,rfl⟩ := lift_pt C b
  rw [h]
  have d := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hx,hy,one_mul] at d
  exact ⟨sq_nonneg _,by nlinarith [norm_nonneg (⟪x,y⟫_ℂ)]⟩

theorem move_pair (h : Agreement C P) (a b c d : Point M) (hL : P.L a b = P.L c d) :
    ∃ e : Equiv.Perm (Point M), (∀ p q, P.L (e p) (e q) = P.L p q) ∧ e a = c ∧ e b = d := by
  obtain ⟨x,hx,rfl⟩ := lift_pt C a
  obtain ⟨y,hy,rfl⟩ := lift_pt C b
  obtain ⟨u,hu,rfl⟩ := lift_pt C c
  obtain ⟨v,hv,rfl⟩ := lift_pt C d
  rw [h,h] at hL
  have hn : ‖⟪x,y⟫_ℂ‖ = ‖⟪u,v⟫_ℂ‖ := by
    nlinarith [norm_nonneg (⟪x,y⟫_ℂ),norm_nonneg (⟪u,v⟫_ℂ)]
  obtain ⟨g,gx,t,ht,gy⟩ := UnitaryTransport.transport x y u v hx hy hu hv hn
  obtain ⟨e,i,k⟩ := realize_motion C P h g
  refine ⟨e,i,(k x hx).trans (Subtype.ext ?_),(k y hy).trans (Subtype.ext ?_)⟩
  · exact congrArg C.proj gx
  · exact (congrArg C.proj gy).trans (phase C _ hv t ht)

theorem axes (h : Agreement C P) :
    ∃ x y, P.L x y = 0 ∧ Invariant.Balanced P x y := by
  obtain ⟨x,y,u,v,w,t,hx,hy,hu,hv,hw,ht,he,m⟩ := balanced_axes
  refine ⟨pt C x hx,pt C y hy,?_,pt C u hu,pt C v hv,pt C w hw,pt C t ht,?_⟩
  · rw [h,he,norm_zero]
    norm_num
  · intro z
    obtain ⟨r,hr,rfl⟩ := lift_pt C z
    unfold Agreement at h
    simp only [h]
    exact m r

theorem coordinates (h : Agreement C P)
    (chord : ∀ x y, Real.sqrt (1-P.L x y) ≤ dist x y)
    (score : Point M → T →ₗ[ℝ] ℝ)
    (unit : ∀ y, score y M.unit = 1)
    (overlap : ∀ x y : Point M, score y x.val = P.L x y) :
    Nonempty (Invariant.Coordinates M plane) := by
  obtain ⟨x,hx,_,_⟩ := third 0 0
  obtain ⟨A,_,_,_⟩ := pair_axes x x hx hx
  obtain ⟨z,m⟩ := real_form C P h A
  exact ⟨⟨P,in_range C P h,chord,incidence C P h,score,unit,overlap,z,m,
    move_pair C P h,axes C P h⟩⟩

end EMG.Projective
