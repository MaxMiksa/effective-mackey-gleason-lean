import EffectiveMackeyGleason.FinitePlane

noncomputable section
namespace EMG.FinitePlane

open Operator
open scoped Matrix.L2OpNorm
open Matrix Module
open scoped Matrix

variable {n : ℕ}

/-- Enlarge a subspace by one direction at a time. -/
theorem extend_subspace (S : Submodule ℂ (Vec n)) {k : ℕ}
    (hS : finrank ℂ S ≤ k) (hk : k ≤ n) :
    ∃ T : Submodule ℂ (Vec n), S ≤ T ∧ finrank ℂ T = k := by
  induction k, hS using Nat.le_induction with
  | base => exact ⟨S, le_rfl, rfl⟩
  | succ k _ ih =>
    obtain ⟨T, hST, hT⟩ := ih (Nat.le_of_succ_le hk)
    have ht : finrank ℂ T < finrank ℂ (Vec n) := by
      simpa [Vec, hT, finrank_euclideanSpace] using (show k < n from hk)
    obtain ⟨u, hu⟩ := T.exists_of_finrank_lt ht
    have huT : u ∉ T := by simpa using hu 1 one_ne_zero
    have hu0 : u ≠ 0 := fun e => huT (e.symm ▸ T.zero_mem)
    let L := Submodule.span ℂ ({u} : Set (Vec n))
    have hL : finrank ℂ L = 1 := finrank_span_singleton hu0
    have hlt : T < T ⊔ L := by
      apply lt_of_le_of_ne le_sup_left
      intro h
      exact huT ((Submodule.span_singleton_le_iff_mem u T).mp (le_trans le_sup_right h.ge))
    refine ⟨T ⊔ L, hST.trans le_sup_left, ?_⟩
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq T L
    omega

/-- A three-dimensional isometric chart containing the given span, even for dependent triples. -/
theorem chart_of_triple (hn : 3 ≤ n) (x y z : Vec n) :
    ∃ e : Vec 3 →ₗᵢ[ℂ] Vec n, ∀ v ∈ Submodule.span ℂ ({x,y,z} : Set (Vec n)),
      ∃ u, e u = v := by
  classical
  have hd : finrank ℂ (Submodule.span ℂ ({x,y,z} : Set (Vec n))) ≤ 3 := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  obtain ⟨T, hT, dimT⟩ := extend_subspace _ hd hn
  let b := (stdOrthonormalBasis ℂ T).reindex (finCongr dimT)
  refine ⟨T.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, ?_⟩
  intro v hv
  let w : T := ⟨v, hT hv⟩
  refine ⟨b.repr w, ?_⟩
  change ((b.repr.symm (b.repr w) : T) : Vec n) = v
  rw [b.repr.symm_apply_apply]

theorem chart_gram (e : Vec 3 →ₗᵢ[ℂ] Vec n) (A : Matrix (Fin n) (Fin 3) ℂ)
    (hA : toEuclideanLin A = e.toLinearMap) : Aᴴ * A = 1 := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_eq_toLin, toLin_mul _ (PiLp.basisFun 2 ℂ (Fin n)), toLin_one,
    ← toEuclideanLin_eq_toLin, ← toEuclideanLin_eq_toLin,
    toEuclideanLin_conjTranspose_eq_adjoint, hA]
  apply LinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  exact e.inner_map_map u v

/-- Conjugation into the matrix corner determined by an orthonormal frame. -/
def frameHom (A : Matrix (Fin n) (Fin 3) ℂ) (hA : Aᴴ * A = 1) :
    NonUnitalStarAlgHom ℂ Plane (Mat n) where
  toFun X := A * X * Aᴴ
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul]
  map_star' X := by
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]

theorem frameHom_injective (A : Matrix (Fin n) (Fin 3) ℂ) (hA : Aᴴ * A = 1) :
    Function.Injective (frameHom A hA) := by
  have left : Function.LeftInverse (fun X : Mat n => Aᴴ * X * A) (frameHom A hA) := by
    intro X
    change Aᴴ * (A * X * Aᴴ) * A = X
    simp only [Matrix.mul_assoc, hA, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  exact left.injective

theorem frameHom_ray (A : Matrix (Fin n) (Fin 3) ℂ) (hA : Aᴴ * A = 1) (u : Vec 3) :
    frameHom A hA (ray u) = ray (toEuclideanLin A u) := by
  have hmul (i : Fin n) (j : Fin 3) :
      (A * ray u) i j = (toEuclideanLin A u) i * star (u j) := by
    change (A * ray u) i j = (∑ k, A i k * u k) * star (u j)
    simp only [Matrix.mul_apply, ray, Finset.sum_mul, mul_assoc]
  ext i j : 2
  change (A * ray u * Aᴴ) i j = (toEuclideanLin A u) i * star (∑ k, A j k * u k)
  rw [Matrix.mul_apply, star_sum, Finset.mul_sum]
  simp only [hmul, conjTranspose_apply, StarMul.star_mul, mul_assoc]

theorem ray_trace_unit {u : Vec n} (hu : ‖u‖ = 1) : Matrix.trace (ray u) = 1 := by
  change inner (𝕜 := ℂ) u u = 1
  rw [inner_self_eq_norm_sq_to_K, hu]
  simp

theorem ray_square_unit {u : Vec n} (hu : ‖u‖ = 1) : ray u * ray u = ray u := by
  have ht : ∑ k, u k * star (u k) = 1 := ray_trace_unit hu
  ext i j : 2
  calc
    (ray u * ray u) i j = u i * (∑ k, u k * star (u k)) * star (u j) := by
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [ray]
      ring
    _ = ray u i j := by rw [ht, mul_one]; rfl

/-- A unit vector in a chart determines a ray in its three-dimensional domain. -/
theorem chart_unit_fit {f : Proj (Mat n) → ℝ} {r : ℝ} (h : LocalFit f r)
    (e : Vec 3 →ₗᵢ[ℂ] Vec n) :
    ∃ φ : sa (Mat n) →L[ℝ] ℝ, ∀ u : Vec 3, ‖u‖ = 1 →
      |readout f (form (e u)) - φ (form (e u))| ≤ r := by
  let A : Matrix (Fin n) (Fin 3) ℂ := toEuclideanLin.symm e.toLinearMap
  have hA : toEuclideanLin A = e.toLinearMap := toEuclideanLin.apply_symm_apply _
  have hG := chart_gram e A hA
  obtain ⟨φ, hφ⟩ := h (frameHom A hG) (frameHom_injective A hG)
  refine ⟨φ, ?_⟩
  intro u hu
  let p : Ray := ⟨ray u, (form u).property, ray_square_unit hu, ray_trace_unit hu⟩
  have heu : ‖e u‖ = 1 := (e.norm_map u).trans hu
  let q : Proj (Mat n) := ⟨form (e u), (form (e u)).property, ray_square_unit heu⟩
  have heq : q.val.val = frameHom A hG p.val := by
    change ray (e u) = frameHom A hG (ray u)
    rw [frameHom_ray, hA]
    rfl
  change |readout f q.val - φ q.val| ≤ r
  rw [readout_proj]
  exact hφ p q heq

theorem form_real_smul (t : ℝ) (v : Vec n) : form (t • v) = t ^ 2 • form v := by
  apply Subtype.ext
  change ray (t • v) = t ^ 2 • ray v
  ext i j : 2
  simp [ray, PiLp.smul_apply, Complex.real_smul, StarMul.star_mul]
  ring

/-- Extend the values on unit rays by homogeneity of degree two. -/
def rayExtension (f : Proj (Mat n) → ℝ) (v : Vec n) : ℝ :=
  ‖v‖ ^ 2 * readout f (form (‖v‖⁻¹ • v))

theorem rayExtension_unit (f : Proj (Mat n) → ℝ) (x : Vec n) (hx : ‖x‖ = 1)
    (p : Proj (Mat n)) (hp : p.val.val = ray x) : rayExtension f x = f p := by
  have heq : form x = p.val := Subtype.ext hp.symm
  simp only [rayExtension, hx, inv_one, one_smul, one_pow, one_mul, heq, readout_proj]

theorem local_to_quadratic {n : ℕ} (hn : 3 ≤ n) {f : Proj (Mat n) → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : LocalFit f r) :
    ∃ g : Vec n → ℝ, QuadraticFit g r ∧ ∀ x : Vec n, ‖x‖ = 1 →
      ∀ p : Proj (Mat n), p.val.val = ray x → g x = f p := by
  refine ⟨rayExtension f, ?_, rayExtension_unit f⟩
  intro x y z
  obtain ⟨e, he⟩ := chart_of_triple hn x y z
  obtain ⟨φ, hφ⟩ := chart_unit_fit h e
  refine ⟨φ, ?_⟩
  intro v hv
  by_cases hv0 : v = 0
  · subst v
    have hz : form (0 : Vec n) = 0 := by
      apply Subtype.ext
      change ray (0 : Vec n) = 0
      ext i j : 2
      simp [ray]
    exact le_trans (by simp [rayExtension, hz]) (mul_nonneg hr (sq_nonneg ‖(0 : Vec n)‖))
  have hn0 := norm_ne_zero_iff.mpr hv0
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ hn0]
  obtain ⟨u, hu⟩ := he w ((Submodule.span ℂ ({x,y,z} : Set (Vec n))).smul_of_tower_mem _ hv)
  have hu1 : ‖u‖ = 1 := by rw [← e.norm_map u, hu, hw]
  have hb := hφ u hu1
  rw [hu] at hb
  have hform : form v = ‖v‖ ^ 2 • form w := by
    rw [← form_real_smul, show ‖v‖ • w = v from smul_inv_smul₀ hn0 v]
  change |‖v‖ ^ 2 * readout f (form w) - φ (form v)| ≤ _
  rw [hform, map_smul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _),
    mul_comm r]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end EMG.FinitePlane
