import EffectiveMackeyGleason.AlbertValues

/-! A real chart has three continuous unit phases. At each point at
least one is the identity, so only two generators are needed. -/

noncomputable section
namespace EMG.Jordan.Albert

variable {Y O : Type*} [TopologicalSpace Y] [NormedAddCommGroup O]
  [NormedSpace ℝ O] [MulOneClass O] [StarMul O]

structure Frame (Y O : Type*) [TopologicalSpace Y] [NormedAddCommGroup O]
    [MulOneClass O] where
  u : C(Y,O)
  v : C(Y,O)
  w : C(Y,O)
  unit : ∀ t, ‖u t‖ = 1 ∧ ‖v t‖ = 1 ∧ ‖w t‖ = 1
  pivot : ∀ t, u t = 1 ∨ v t = 1 ∨ w t = 1

def Frame.axis (g : Frame Y O) (i : Fin 3) (t : Y) : O :=
  ![g.v t * star (g.w t), g.w t * star (g.u t), g.u t * star (g.v t)] i

def Frame.model (g : Frame Y O) : Set (FieldSpace Y O) :=
  {p | p ∈ projections ∧ ∀ i t, ∃ a : ℝ, p.2 i t = a • g.axis i t}

theorem Frame.bits (g : Frame Y O) (A : Composition O) : Albert.bits ⊆ g.model := by
  intro p hp
  exact ⟨bits_subset A hp,fun i t => ⟨0,by simp [hp.1]⟩⟩

theorem Frame.ray (g : Frame Y O) (A : Composition O) {p : FieldSpace Y O}
    (hp : p ∈ g.model) (i : Fin 3) : Albert.ray i (entry i p) ⊆ g.model := by
  rintro _ ⟨u,hu,hux,rfl⟩
  refine ⟨corner_mem A i hu,fun j t => ?_⟩
  by_cases e : j = i
  · subst j
    obtain ⟨a,ha⟩ := hp.2 i t
    obtain ⟨b,hb⟩ := hux t
    change u t = b • p.2 i t at hb
    exact ⟨(1/2)*(b*a),by simp [corner,slot_apply,hb,ha,smul_smul,mul_assoc]⟩
  · exact ⟨0,by simp [corner,slot_apply,e]⟩

variable [CompactSpace Y] [T2Space Y] [ProperSpace O] [ContinuousMul O] [ContinuousStar O]
  [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [StarModule ℝ O]

theorem realChart (A : Composition O) (h : Extreme Y)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖)
    {p : FieldSpace Y O} (hp : p ∈ projections) : ∃ g : Frame Y O, p ∈ g.model := by
  obtain ⟨f,hf,ef⟩ := continuousFrame (stoneanProjective h) A.unit nm ns
    (p.2 0).continuous (p.2 1).continuous (p.2 2).continuous (fun t => ⟨_,_,_,hp t⟩)
  let g : Frame Y O := {
    u := ⟨fun t => (f t).1.1,hf.fst.fst⟩
    v := ⟨fun t => (f t).1.2.1,hf.fst.snd.fst⟩
    w := ⟨fun t => (f t).1.2.2,hf.fst.snd.snd⟩
    unit := fun t => by
      simpa [Metric.mem_sphere] using (ef t).1.1
    pivot := fun t => (ef t).2.1 }
  refine ⟨g,hp,fun i t => ?_⟩
  fin_cases i
  · exact ⟨_,(ef t).2.2.1⟩
  · exact ⟨_,(ef t).2.2.2.1⟩
  · exact ⟨_,(ef t).2.2.2.2⟩

end EMG.Jordan.Albert
