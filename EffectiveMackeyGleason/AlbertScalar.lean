import EffectiveMackeyGleason.AlbertCover
import EffectiveMackeyGleason.AlbertRead
import EffectiveMackeyGleason.AlbertMatrix

/-! Scalar test domains for the three local estimates. The complex cost
is needed only on a balanced corner, not on a full matrix field. -/

noncomputable section
namespace EMG.Jordan.Albert
open scoped RealInnerProductSpace

variable {Y O : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O] [MulOneClass O] [StarMul O]
  [ContinuousMul O]

namespace Chart

variable (g : Chart Y O) (A : Composition O)
    (nm : ∀ x y : O, ‖x*y‖ = ‖x‖*‖y‖) (ns : ∀ x : O, ‖star x‖ = ‖x‖)

include nm in
omit [CompactSpace Y] [InnerProductSpace ℝ O] in
theorem second_unit (t : Y) : ‖g.second t‖ = 1 := by
  change ‖g.u t * g.j t‖ = 1
  rw [nm,g.unit,(g.imag t).1,one_mul]

include A nm ns in
omit [CompactSpace Y] in
theorem encode_norm (x : C(Y,ℂ)) (t : Y) : ‖g.encode x t‖ = ‖x t‖ := by
  have e : ⟪g.u t,g.second t⟫ = 0 := g.orthogonal A nm ns t
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(x t).re • g.u t + (x t).im • g.second t‖^2 = _
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,e,
    norm_smul,norm_smul,g.unit,g.second_unit nm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Real.norm_eq_abs,sq_abs]
  ring

include A nm ns in
theorem decode_encode (x : C(Y,ℂ)) : g.decode (g.encode x) = x := by
  ext t
  all_goals
    have a : ⟪g.u t,g.second t⟫ = 0 := g.orthogonal A nm ns t
    have b : ⟪g.second t,g.u t⟫ = 0 := by rw [real_inner_comm,a]
    rw [decode_apply]
    simp [encode,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      g.unit,g.second_unit nm,a,b]

omit [CompactSpace Y] in
theorem encode_mem (x : C(Y,ℂ)) : g.encode x ∈ g.space :=
  fun t => Submodule.mem_span_pair.mpr ⟨(x t).re,(x t).im,rfl⟩

include A nm ns in
theorem encode_decode {x : C(Y,O)} (hx : x ∈ g.space) : g.encode (g.decode x) = x := by
  ext t
  have a : ⟪g.u t,g.second t⟫ = 0 := g.orthogonal A nm ns t
  have b : ⟪g.second t,g.u t⟫ = 0 := by rw [real_inner_comm,a]
  have hs : x t ∈ Submodule.span ℝ ({g.u t,g.second t} : Set O) := hx t
  obtain ⟨c,d,hcd⟩ := Submodule.mem_span_pair.mp hs
  simp only [encode,ContinuousMap.coe_mk,decode_apply]
  rw [← hcd]
  simp [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    g.unit,g.second_unit nm,a,b]

/-- Extension by zero outside the chosen off-diagonal position. -/
def cornerMap (i : Fin 3) (p : FieldSpace Y ℂ) : FieldSpace Y O :=
  (p.1,(slot i (g.encode (p.2 i))).2)

def cornerRead (i : Fin 3) : FieldSpace Y O →L[ℝ] FieldSpace Y ℂ :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => C(Y,ℂ)) i).comp
      (g.decode.comp (entry i)))

omit [CompactSpace Y] in
theorem half_encode (x : C(Y,ℂ)) :
    g.encode ((1/2 : ℝ) • x) = (1/2 : ℝ) • g.encode x := by
  ext t
  simp [encode,Complex.real_smul,smul_add,smul_smul]

include A nm ns in
omit [CompactSpace Y] in
theorem map_corner (i : Fin 3) (x : C(Y,ℂ)) :
    g.cornerMap i (corner i x) = corner i (g.encode x) := by
  apply Prod.ext
  · funext k
    ext t
    by_cases h : k = i <;> simp [cornerMap,corner,h,g.encode_norm A nm ns]
  · simp only [cornerMap,corner,slot_apply,if_true,g.half_encode]

include A nm ns in
theorem read_corner (i : Fin 3) (x : C(Y,ℂ)) :
    g.cornerRead i (corner i (g.encode x)) = corner i x := by
  apply Prod.ext
  · funext k
    ext t
    by_cases h : k = i <;> simp [cornerRead,corner,h,g.encode_norm A nm ns]
  · change (slot i (g.decode ((slot i ((1/2 : ℝ) • g.encode x)).2 i))).2 = _
    rw [slot_apply,if_pos rfl,map_smul,g.decode_encode A nm ns]
    rfl

include A nm ns in
theorem test_image (i : Fin 3) : tests i g.space = g.cornerMap i '' tests i ⊤ := by
  ext p
  constructor
  · rintro ⟨x,hx,hb,rfl⟩
    have he := g.encode_decode A nm ns hx
    refine ⟨corner i (g.decode x),⟨_,Submodule.mem_top,?_,rfl⟩,?_⟩
    · intro t
      rw [← g.encode_norm A nm ns,he]
      exact hb t
    · rw [g.map_corner A nm ns,he]
  · rintro ⟨_,⟨x,_,hb,rfl⟩,rfl⟩
    rw [g.map_corner A nm ns]
    exact ⟨_,g.encode_mem x,fun t => by rw [g.encode_norm A nm ns]; exact hb t,rfl⟩

include A nm ns in
theorem fit (i : Fin 3) {μ : FieldSpace Y O → ℝ} {c : ℝ}
    (fit : ∃ L, Fits (μ ∘ g.cornerMap i) (tests i ⊤) c L) :
    ∃ L, Fits μ (tests i g.space) c L := by
  obtain ⟨L,hL⟩ := fit
  rw [g.test_image A nm ns]
  refine ⟨L.comp (g.cornerRead i),?_⟩
  rintro _ ⟨_,⟨x,hx,hb,rfl⟩,rfl⟩
  rw [ContinuousLinearMap.comp_apply,g.map_corner A nm ns,g.read_corner A nm ns,
    ← g.map_corner A nm ns]
  exact hL _ ⟨x,hx,hb,rfl⟩

end Chart
end EMG.Jordan.Albert
