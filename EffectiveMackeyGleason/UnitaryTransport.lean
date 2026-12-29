import EffectiveMackeyGleason.ComplexCharts

noncomputable section
namespace EMG.UnitaryTransport
open ComplexCharts
open scoped InnerProductSpace ComplexConjugate

def basis (A : Axes) : OrthonormalBasis (Fin 3) ℂ Space :=
  OrthonormalBasis.mk (axes_orthonormal A)
    ((axes_orthonormal A).linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [finrank_euclideanSpace])).ge

def changeBasis (A B : Axes) : Space ≃ₗᵢ[ℂ] Space :=
  (basis A).repr.trans (basis B).repr.symm

theorem changeBasis_apply (A B : Axes) (i : Fin 3) :
    changeBasis A B (basis A i) = basis B i := by
  apply (basis B).repr.injective
  simp [changeBasis]

theorem orthogonal_pair {x y u v : Space}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hxy : ⟪x,y⟫_ℂ = 0) (huv : ⟪u,v⟫_ℂ = 0) :
    ∃ g : Space ≃ₗᵢ[ℂ] Space, g x = u ∧ g y = v := by
  obtain ⟨z,hz,hxz,hyz⟩ := third x y
  obtain ⟨w,hw,huw,hvw⟩ := third u v
  let A : Axes := ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩
  let B : Axes := ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩
  refine ⟨changeBasis A B,?_,?_⟩
  · simpa [basis,OrthonormalBasis.coe_mk,A,B] using changeBasis_apply A B 0
  · simpa [basis,OrthonormalBasis.coe_mk,A,B] using changeBasis_apply A B 1

/-- The orthogonal direction is arbitrary when the residual vanishes. -/
theorem decompose (x y : Space) (hx : ‖x‖ = 1) :
    ∃ z : Space, ‖z‖ = 1 ∧ ⟪x,z⟫_ℂ = 0 ∧
      ⟪x,y⟫_ℂ • x + (‖y - ⟪x,y⟫_ℂ • x‖ : ℂ) • z = y := by
  let r := y - ⟪x,y⟫_ℂ • x
  have h : ⟪x,r⟫_ℂ = 0 := by
    unfold r
    rw [inner_sub_right,inner_smul_right,unit_inner hx,mul_one,sub_self]
  suffices ∃ z : Space, ‖z‖ = 1 ∧ ⟪x,z⟫_ℂ = 0 ∧ (‖r‖ : ℂ) • z = r by
    obtain ⟨z,hz,ho,he⟩ := this
    refine ⟨z,hz,ho,?_⟩
    change ⟪x,y⟫_ℂ • x + (‖r‖ : ℂ) • z = y
    rw [he]
    exact add_sub_cancel _ _
  by_cases hr : r = 0
  · obtain ⟨z,hz,hxz,_⟩ := third x x
    exact ⟨z,hz,hxz,by simp [hr]⟩
  have hn : (‖r‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hr
  refine ⟨_,normalize r hr,?_,smul_inv_smul₀ hn _⟩
  rw [inner_smul_right,h,mul_zero]

theorem residual_length {x y u v : Space}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪x,y⟫_ℂ = ⟪u,v⟫_ℂ) :
    ‖y - ⟪x,y⟫_ℂ • x‖ = ‖v - ⟪u,v⟫_ℂ • u‖ := by
  have h' : ⟪y,x⟫_ℂ = ⟪v,u⟫_ℂ := by
    rw [← inner_conj_symm,h,inner_conj_symm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),inner_smul_right,inner_smul_right,
    norm_smul,norm_smul,h,h',hx,hy,hu,hv]

theorem exact_pair {x y u v : Space}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪x,y⟫_ℂ = ⟪u,v⟫_ℂ) :
    ∃ g : Space ≃ₗᵢ[ℂ] Space, g x = u ∧ g y = v := by
  obtain ⟨z,hz,hxz,ey⟩ := decompose x y hx
  obtain ⟨w,hw,huw,ev⟩ := decompose u v hu
  obtain ⟨g,hg,hg'⟩ := orthogonal_pair hx hz hu hw hxz huw
  have he := congrArg g ey
  rw [map_add,map_smul,map_smul,hg,hg',residual_length hx hy hu hv h,h,ev] at he
  exact ⟨g,hg,he.symm⟩

theorem transport (x y u v : Space)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ‖⟪x,y⟫_ℂ‖ = ‖⟪u,v⟫_ℂ‖) :
    ∃ g : Space ≃ₗᵢ[ℂ] Space, g x = u ∧ ∃ t : ℂ, ‖t‖ = 1 ∧ g y = t • v := by
  obtain ⟨s,hs,es⟩ := adjust ⟪x,y⟫_ℂ
  obtain ⟨t,ht,et⟩ := adjust ⟪u,v⟫_ℂ
  have e : ⟪x,s • y⟫_ℂ = ⟪u,t • v⟫_ℂ := by
    rw [inner_smul_right,inner_smul_right,es,et,h]
  obtain ⟨g,hg,hg'⟩ := exact_pair hx (by rw [norm_smul,hs,hy,one_mul]) hu
    (by rw [norm_smul,ht,hv,one_mul]) e
  have hn : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  refine ⟨g,hg,s⁻¹*t,by rw [norm_mul,norm_inv,hs,ht,inv_one,one_mul],?_⟩
  rw [map_smul] at hg'
  rw [mul_smul,← hg',inv_smul_smul₀ hn]

end EMG.UnitaryTransport
