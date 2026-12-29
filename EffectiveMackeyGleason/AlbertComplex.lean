import EffectiveMackeyGleason.AlbertPlanes
import EffectiveMackeyGleason.AlbertValues

/-! The moving complex corner is determined by a unit phase and a moving
imaginary unit. Its test set consists only of balanced projections. -/

noncomputable section
namespace EMG.Jordan.Albert

variable {Y O : Type*} [TopologicalSpace Y] [NormedAddCommGroup O]
  [InnerProductSpace ℝ O] [MulOneClass O] [StarMul O]

structure Chart (Y O : Type*) [TopologicalSpace Y] [NormedAddCommGroup O]
    [MulOneClass O] [StarMul O] where
  u : C(Y,O)
  j : C(Y,O)
  unit : ∀ t, ‖u t‖ = 1
  imag : ∀ t, ‖j t‖ = 1 ∧ star (j t) = -j t ∧ j t * j t = -(1:O)

def Chart.fibre (g : Chart Y O) (t : Y) : Submodule ℝ O :=
  Submodule.span ℝ {g.u t, g.u t * g.j t}

def Chart.space (g : Chart Y O) : Submodule ℝ C(Y,O) where
  carrier := {x | ∀ t, x t ∈ g.fibre t}
  add_mem' := fun hx hy t => (g.fibre t).add_mem (hx t) (hy t)
  zero_mem' := fun t => (g.fibre t).zero_mem
  smul_mem' := fun a _ hx t => (g.fibre t).smul_mem a (hx t)

def tests (i : Fin 3) (M : Submodule ℝ C(Y,O)) : Set (FieldSpace Y O) :=
  {p | ∃ x ∈ M, binary x ∧ p = corner i x}

theorem ray_subset (g : Chart Y O) (i : Fin 3) {x : C(Y,O)} (hx : x ∈ g.space) :
    ray i x ⊆ tests i g.space := by
  rintro _ ⟨u,hu,hux,rfl⟩
  refine ⟨u,fun t => ?_,hu,rfl⟩
  obtain ⟨a,ha⟩ := hux t
  rw [ha]
  exact (g.fibre t).smul_mem _ (hx t)

variable [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

omit [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem rightAdd (A : Composition O) (u x y : O) : u * (x+y) = u*x + u*y := by
  have h := A.rightSub u (x+y) y
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

variable [CompactSpace Y] [T2Space Y] [ProperSpace O] [ContinuousMul O] [ContinuousStar O]

theorem pairChart (A : Composition O) (h : Extreme Y) (x y : C(Y,O)) :
    ∃ g : Chart Y O, x ∈ g.space ∧ y ∈ g.space := by
  obtain ⟨u,j,a,b,hu,hj,_,_,e⟩ := A.complexPair h x.continuous y.continuous
  let g : Chart Y O := ⟨⟨u,hu⟩,⟨j,hj⟩,fun t => (e t).1,fun t =>
    ⟨(e t).2.1,(e t).2.2.1,(e t).2.2.2.1⟩⟩
  refine ⟨g,fun t => ?_,fun t => ?_⟩
  · change x t ∈ Submodule.span ℝ ({u t,u t * j t} : Set O)
    rw [(e t).2.2.2.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · change y t ∈ Submodule.span ℝ ({u t,u t * j t} : Set O)
    refine Submodule.mem_span_pair.mpr ⟨a t,b t,?_⟩
    rw [(e t).2.2.2.2.2,rightAdd A,mul_smul_comm,mul_one,mul_smul_comm]

theorem fixedChart (A : Composition O) (h : Extreme Y) (b : Axes O) (i : Fin 4) :
    ∃ g : Chart Y O, ∀ x, (coordinates Y b).plane i x ∈ g.space := by
  obtain ⟨g,h₀,h₁⟩ := pairChart A h (ContinuousMap.const Y (b (i,0)))
    (ContinuousMap.const Y (b (i,1)))
  refine ⟨g,fun x t => ?_⟩
  rw [plane_apply]
  exact (g.fibre t).add_mem ((g.fibre t).smul_mem _ (h₀ t)) ((g.fibre t).smul_mem _ (h₁ t))

def planeCover (A : Composition O) (h : Extreme Y) (b : Axes O) (i : Fin 3)
    {μ F : FieldSpace Y O → ℝ} {c : ℝ}
    (fit : ∀ g : Chart Y O, ∃ L, Fits μ (tests i g.space) c L)
    (vals : ∀ x, Jordan.Layers μ (ray i x) (slot i x) (F (slot i x)) (2*‖x‖)) :
    PlaneCover μ F (slot i) c :=
  (coordinates Y b).cover μ F (slot i) c (Set.range Chart.space) (tests i)
    (by rintro _ ⟨g,rfl⟩; exact fit g)
    (by
      rintro _ ⟨g,rfl⟩ x hx
      exact Layers.enlarge (vals x) (ray_subset g i hx))
    (by
      intro x y
      obtain ⟨g,hx,hy⟩ := pairChart A h x y
      exact ⟨g.space,⟨g,rfl⟩,hx,hy⟩)
    (by
      intro k
      obtain ⟨g,hg⟩ := fixedChart A h b k
      exact ⟨g.space,⟨g,rfl⟩,hg⟩)

end EMG.Jordan.Albert
