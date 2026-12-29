import EffectiveMackeyGleason.AlbertFields

/-! Exact equivalence of the cyclic equations with matrix idempotence.
Products of three octonions never occur in this calculation. -/

noncomputable section
namespace EMG.Jordan.Albert

variable {Y O : Type*} [TopologicalSpace Y] [NormedAddCommGroup O]
  [NormedSpace ℝ O] [MulOneClass O] [StarMul O] [StarModule ℝ O]
  [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

theorem square (A : Composition O) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {p : FieldSpace Y O} (hp : p ∈ projections) (t : Y) :
    matrix p t * matrix p t = matrix p t := by
  have q (x : O) : star x * x = ‖x‖^2 • (1:O) := by
    simpa only [star_star,ns] using A.normSquare (star x)
  have d (a : ℝ) : (a • (1:O)) * (a • (1:O)) = a^2 • (1:O) := by
    rw [smul_mul_assoc,one_mul,smul_smul,pow_two]
  have starEdge {u v w : O} {a : ℝ} (e : a • u = star v * star w) :
      w * v = a • star u := by
    simpa only [star_smul,star_trivial,star_mul,star_star] using congrArg star e.symm
  have H := hp t
  have x := H.edgeX
  have y := H.edgeY
  have z := H.edgeZ
  have X := starEdge x
  have Y' := starEdge y
  have Z := starEdge z
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [matrix,d,A.normSquare,q,← x,← y,← z,X,Y',Z,
    smul_mul_assoc,mul_smul_comm]
  all_goals first
    | rw [← add_smul,← add_smul]; congr 1; linarith [H.rowA,H.rowB,H.rowC]
    | rw [sub_smul,sub_smul,one_smul]; abel

theorem projections_eq (A : Composition O) (ns : ∀ x : O, ‖star x‖ = ‖x‖) :
    (projections : Set (FieldSpace Y O)) =
    {p | ∀ t, (matrix p t).IsHermitian ∧ matrix p t * matrix p t = matrix p t} := by
  ext p
  exact ⟨fun hp t => ⟨hermitian p t,square A ns hp t⟩,
    fun hp => ofMatrix A ns (fun t => (hp t).1) (fun t => (hp t).2)⟩

end EMG.Jordan.Albert
