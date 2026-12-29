import EffectiveMackeyGleason.AlbertReal

/-! Binary phase cancellation for real charts, with no associativity
assumption on the fibre. -/

noncomputable section
namespace EMG.Jordan.Albert
variable {Y O : Type*} [TopologicalSpace Y] [NormedAddCommGroup O]
  [NormedSpace ℝ O] [MulOneClass O] [StarMul O] [StarModule ℝ O]
  [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

omit [StarModule ℝ O] in
theorem phaseCancel (A : Composition O) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {u v w : O} (hu : ‖u‖ = 1) (h : u = 1 ∨ v = 1 ∨ w = 1) :
    star (u * star v) * star (w * star u) = v * star w := by
  rw [star_mul,star_mul,star_star,star_star]
  rcases h with rfl | rfl | rfl
  · simp
  · simpa using A.cancel ((ns u).trans hu) (star w)
  · simpa only [star_mul,star_star,star_one,one_mul,mul_one] using
      congrArg star (A.cancel ((ns u).trans hu) (star v))

namespace Frame

omit [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [NormedSpace ℝ O] in
theorem norm_axis (g : Frame Y O) (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖)
    (ns : ∀ x : O, ‖star x‖ = ‖x‖) (i : Fin 3) (t : Y) : ‖g.axis i t‖ = 1 := by
  obtain ⟨a,b,c⟩ := g.unit t
  fin_cases i <;> simp [axis,nm,ns,a,b,c]

omit [StarModule ℝ O] in
theorem axes (g : Frame Y O) (A : Composition O) (ns : ∀ x : O, ‖star x‖ = ‖x‖) (t : Y) :
    star (g.axis 2 t) * star (g.axis 1 t) = g.axis 0 t ∧
    star (g.axis 0 t) * star (g.axis 2 t) = g.axis 1 t ∧
    star (g.axis 1 t) * star (g.axis 0 t) = g.axis 2 t := by
  obtain ⟨a,b,c⟩ := g.unit t
  have p := g.pivot t
  exact ⟨phaseCancel A ns a p,
    phaseCancel (v := g.w t) (w := g.u t) A ns b (by tauto),
    phaseCancel (v := g.u t) (w := g.v t) A ns c (by tauto)⟩

theorem scalarEdge {u v w : O} (hu : ‖u‖ = 1) (e : star w * star v = u)
    (d x y z : ℝ) :
    d • (x • u) = star (z • w) * star (y • v) ↔ d • x = star z * star y := by
  rw [star_smul,star_smul,star_trivial z,star_trivial y,smul_mul_assoc,mul_smul_comm,e,
    smul_smul,smul_smul,smul_eq_mul]
  exact (smul_left_injective ℝ (norm_ne_zero_iff.mp (by rw [hu]; norm_num))).eq_iff

variable [ContinuousMul O] [ContinuousStar O]

omit [StarModule ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [NormedSpace ℝ O] in
theorem axis_continuous (g : Frame Y O) (i : Fin 3) : Continuous (g.axis i) := by
  fin_cases i
  · exact g.v.continuous.mul g.w.continuous.star
  · exact g.w.continuous.mul g.u.continuous.star
  · exact g.u.continuous.mul g.v.continuous.star

def push (g : Frame Y O) (p : FieldSpace Y ℝ) : FieldSpace Y O :=
  (p.1,fun i => ⟨fun t => p.2 i t • g.axis i t,
    (p.2 i).continuous.smul (g.axis_continuous i)⟩)

theorem push_iff (g : Frame Y O) (A : Composition O)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    (p : FieldSpace Y ℝ) : g.push p ∈ projections ↔ p ∈ projections := by
  apply forall_congr'
  intro t
  obtain ⟨e,f,k⟩ := g.axes A ns t
  have h (i : Fin 3) := g.norm_axis nm ns i t
  have ex := scalarEdge (h 0) e
  have ey := scalarEdge (h 1) f
  have ez := scalarEdge (h 2) k
  constructor
  · intro H
    exact ⟨by simpa [push,norm_smul,h] using H.rowA,
      by simpa [push,norm_smul,h] using H.rowB,
      by simpa [push,norm_smul,h] using H.rowC,
      (ex _ _ _ _).mp H.edgeX,(ey _ _ _ _).mp H.edgeY,(ez _ _ _ _).mp H.edgeZ⟩
  · intro H
    exact ⟨by simpa [push,norm_smul,h] using H.rowA,
      by simpa [push,norm_smul,h] using H.rowB,
      by simpa [push,norm_smul,h] using H.rowC,
      (ex _ _ _ _).mpr H.edgeX,(ey _ _ _ _).mpr H.edgeY,(ez _ _ _ _).mpr H.edgeZ⟩

end Frame
end EMG.Jordan.Albert
