import EffectiveMackeyGleason.Closure
import EffectiveMackeyGleason.MatrixTrace
import Mathlib.Data.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

open Matrix Filter Topology EMG.Closure
open scoped Kronecker

namespace EMG.Tower

abbrev Block (k : ℕ) := Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ

noncomputable def pair (k : ℕ) : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 k).symm)

noncomputable def tensor {k : ℕ} (a : Block k) (b : Matrix (Fin 2) (Fin 2) ℂ) : Block (k+1) :=
  reindexAlgEquiv ℂ ℂ (pair k) (a ⊗ₖ b)

theorem tensor_mul {k : ℕ} (a c : Block k) (b d : Matrix (Fin 2) (Fin 2) ℂ) :
    tensor a b * tensor c d = tensor (a * c) (b * d) := by
  unfold tensor
  rw [← map_mul, mul_kronecker_mul]

theorem tensor_star {k : ℕ} (a : Block k) (b : Matrix (Fin 2) (Fin 2) ℂ) :
    star (tensor a b) = tensor (star a) (star b) := by
  unfold tensor
  rw [reindexAlgEquiv_apply, reindexAlgEquiv_apply, star_eq_conjTranspose,
    conjTranspose_reindex]
  congr 1
  ext ⟨i,j⟩ ⟨l,m⟩
  simp [kronecker_apply, mul_comm]

theorem tensor_one (k : ℕ) : tensor (1 : Block k) 1 = 1 := by
  unfold tensor
  rw [one_kronecker_one, map_one]

variable {R : Type*} [CStarAlgebra R] [Nontrivial R]

structure Chain (R : Type*) [CStarAlgebra R] where
  incl : ∀ k, Block k →⋆ₐ[ℂ] R
  compat : ∀ k a, incl (k+1) (tensor a 1) = incl k a

theorem faithful {k : ℕ} (f : Block k →⋆ₐ[ℂ] R) : Function.Injective f :=
  f.toAlgHom.toRingHom.injective

def stages (T : Chain R) (k : ℕ) : Set R := Set.range (T.incl k)

omit [Nontrivial R] in
theorem nested (T : Chain R) : Monotone (stages T) := by
  apply monotone_nat_of_le_succ
  rintro k _ ⟨a,rfl⟩
  exact ⟨_, T.compat k a⟩

noncomputable def rotate {k : ℕ} (u : unitary (Block k)) : Block k →⋆ₐ[ℂ] Block k where
  toFun a := u.val * a * star u.val
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [mul_add, add_mul]
  map_mul' a b := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (star u.val) u.val,
      unitary.coe_star_mul_self, mul_one, mul_assoc u.val a b]
  commutes' c := by
    rw [← Algebra.commutes, mul_assoc, ← unitary.coe_star, unitary.coe_mul_star_self, mul_one]
  map_star' a := by simp [mul_assoc]

noncomputable def diagMap {k : ℕ} : (Fin (2^k) → ℂ) →⋆ₐ[ℂ] Block k :=
  { diagonalAlgHom ℂ with
    map_star' := fun a => (diagonal_conjTranspose a).symm }

omit [Nontrivial R] in
theorem real_map {A : Type*} [Ring A] [Algebra ℂ A] [Algebra ℝ A] [IsScalarTower ℝ ℂ A]
    [Star A] (f : A →⋆ₐ[ℂ] R) (r : ℝ) (x : A) :
    f (r • x) = r • f x :=
  by rw [← IsScalarTower.algebraMap_smul ℂ r x, map_smul, IsScalarTower.algebraMap_smul]

def points (T : Chain R) (k : ℕ) : Set R := {x | x ∈ stages T k ∧ Projection x}

def space (T : Chain R) (k : ℕ) : Submodule ℝ R where
  carrier := {x | x ∈ stages T k ∧ star x = x}
  zero_mem' := ⟨⟨0,map_zero _⟩,star_zero _⟩
  add_mem' := by
    rintro _ _ ⟨⟨a,rfl⟩,ha⟩ ⟨⟨b,rfl⟩,hb⟩
    exact ⟨⟨_,map_add _ a b⟩, by rw [star_add,ha,hb]⟩
  smul_mem' := by
    rintro c _ ⟨⟨a,rfl⟩,ha⟩
    refine ⟨⟨_,real_map (T.incl k) c a⟩, ?_⟩
    rw [← Complex.coe_smul, star_smul, ha, Complex.star_def, Complex.conj_ofReal]

omit [Nontrivial R]  in
theorem projection_norm {x : R} (hx : Projection x) (hne : x ≠ 0) : ‖x‖ = 1 := by
  have h := CStarRing.norm_star_mul_self (x := x)
  rw [hx.1.star_eq,hx.2] at h
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hne) (by rw [mul_one, ← h])

noncomputable def atom {k : ℕ} (i : ℕ) : Fin (2^k) → ℂ :=
  fun j => if i = j.val then 1 else 0

theorem atom_sum (k : ℕ) (b : ℕ → ℝ) :
    (∑ i ∈ Finset.range (2^k), b i • (atom i : Fin (2^k) → ℂ)) =
      fun j => (b j.val : ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.smul_apply, atom, j.isLt]

theorem atom_subset (k : ℕ) (s : Finset ℕ) (j : Fin (2^k)) :
    (∑ i ∈ s, (atom i : Fin (2^k) → ℂ)) j = if j.val ∈ s then 1 else 0 := by
  simp [Finset.sum_apply, atom]

omit [Nontrivial R]  in
theorem atom_proj {k : ℕ} (f : (Fin (2^k) → ℂ) →⋆ₐ[ℂ] R) (s : Finset ℕ) :
    Projection (∑ i ∈ s, f (atom i)) := by
  rw [← map_sum]
  constructor
  · change star _ = _
    rw [← map_star]
    congr 1
    funext j
    simp only [Pi.star_apply, atom_subset]
    split <;> simp
  · rw [← map_mul]
    congr 1
    funext j
    simp only [Pi.mul_apply, atom_subset]
    split <;> simp

theorem diagonalize (T : Chain R) (k : ℕ) {x : R} (hx : x ∈ space T k) :
    FiniteDiagonal x (points T k) := by
  obtain ⟨⟨a,rfl⟩,ha⟩ := hx
  have herm : a.IsHermitian := faithful (T.incl k) (by
    change T.incl k (star a) = _
    rw [map_star,ha])
  let g := (rotate herm.eigenvectorUnitary).comp (diagMap (k := k))
  let f := (T.incl k).comp g
  let r : ℕ → ℝ := fun i => if h : i < 2^k then herm.eigenvalues ⟨i,h⟩ else 0
  have rep : T.incl k a = f (fun j => (r j.val : ℂ)) := by
    have he : (fun j : Fin (2^k) => (r j.val : ℂ)) =
        RCLike.ofReal ∘ herm.eigenvalues := by
      funext j
      simp only [r, dif_pos j.isLt, Function.comp_apply]
      rfl
    rw [he]
    exact congrArg (T.incl k) herm.spectral_theorem
  have expand (b : ℕ → ℝ) :
      ∑ i ∈ Finset.range (2^k), b i • f (atom i) = f (fun j => (b j.val : ℂ)) := by
    simp_rw [← real_map f, ← map_sum, atom_sum]
  refine ⟨Finset.range (2^k), fun i => f (atom i), r, rep.trans (expand r).symm, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · apply projection_norm
      · simpa using atom_proj f {i}
      intro hz
      have h0 : g (atom i) = 0 := faithful (T.incl k) (hz.trans (map_zero _).symm)
      have hd : diagonal (atom i : Fin (2^k) → ℂ) = 0 := by
        let u := herm.eigenvectorUnitary
        change u.val * diagonal _ * star u.val = 0 at h0
        have h := congrArg (fun y => star u.val * y * u.val) h0
        dsimp only at h
        rw [← mul_assoc, ← mul_assoc, unitary.coe_star_mul_self,
          one_mul, mul_assoc, unitary.coe_star_mul_self, mul_one, mul_zero, zero_mul] at h
        exact h
      let j : Fin (2^k) := ⟨i,Finset.mem_range.mp hi⟩
      have hh := congrArg (fun y : Block k => y j j) hd
      simp [atom,j] at hh
    · rw [rep, ← map_mul, ← real_map f]
      congr 1
      funext j
      simp only [Pi.mul_apply, Pi.smul_apply, atom, Complex.real_smul]
      split
      · next h => rw [h]
      · simp
  · intro t _
    exact ⟨⟨∑ i ∈ t, g (atom i), map_sum _ _ _⟩, atom_proj f t⟩
  · intro b M hM hb
    rw [expand]
    apply (NonUnitalStarAlgHom.norm_apply_le f _).trans
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb _ (Finset.mem_range.mpr j.isLt)

omit [Nontrivial R] in
theorem points_space (T : Chain R) (k : ℕ) : points T k ⊆ (space T k : Set R) :=
  fun _ hx => ⟨hx.1,hx.2.1.star_eq⟩

theorem spectral (T : Chain R) (k : ℕ) : SpectralStage (space T k) (points T k) := by
  intro x
  obtain ⟨s,e,r,he,ha,hp,_⟩ := diagonalize T k x.property
  have hm (i : ℕ) (hi : i ∈ s) : e i ∈ space T k := by
    apply points_space
    simpa using hp {i} (Finset.singleton_subset_iff.mpr hi)
  let d : ℕ → space T k := fun i => if h : i ∈ s then ⟨e i, hm i h⟩ else 0
  have hd (i : ℕ) (hi : i ∈ s) : (d i : R) = e i := by simp [d,hi]
  refine ⟨s,r,d,?_,?_,?_⟩
  · apply Subtype.ext
    rw [Submodule.coe_sum, he]
    exact Finset.sum_congr rfl fun i hi => by rw [Submodule.coe_smul_of_tower, hd i hi]
  · intro i hi
    have h := norm_mul_le (x : R) (e i)
    rw [(ha i hi).2,norm_smul,(ha i hi).1,mul_one,mul_one,Real.norm_eq_abs] at h
    exact h
  · intro t ht
    rw [Submodule.coe_sum, Finset.sum_congr (rfl : t = t) (fun i hi => hd i (ht hi))]
    exact hp _ ht

def core (T : Chain R) : Set R := ⋃ k, stages T k

def projections (T : Chain R) : Set R := {p | p ∈ closure (core T) ∧ Projection p}

theorem dense (T : Chain R) : projections T ⊆ closure (⋃ k, points T k) := by
  rintro p ⟨hp,hpr⟩
  let sym : R → R := fun x => (1/2 : ℝ) • (x + star x)
  have hc : Continuous sym := by unfold sym; fun_prop
  have hs : sym p = p := by
    unfold sym
    rw [hpr.1.star_eq, ← two_smul ℝ p, smul_smul]
    norm_num
  have h : p ∈ closure (sym '' core T) := hs ▸ (image_closure_subset_closure_image hc
    (Set.mem_image_of_mem sym hp))
  apply projection_density _ hpr h
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨k,a,rfl⟩ := Set.mem_iUnion.mp hx
  have hm : sym (T.incl k a) ∈ space T k := by
    constructor
    · refine ⟨(1/2 : ℝ) • (a + star a), ?_⟩
      rw [real_map, map_add, map_star]
    · unfold sym
      rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
        star_add, star_star, add_comm]
  obtain ⟨s,e,r,h₁,h₂,h₃,h₄⟩ := diagonalize T k hm
  exact ⟨s,e,r,h₁,h₂,fun t ht => Set.mem_iUnion.mpr ⟨k,h₃ t ht⟩,h₄⟩

theorem fit_cofinal (T : Chain R) (v : ℕ → ℕ) (hv : Monotone v)
    (hu : ∀ k, ∃ n, k ≤ v n) (f : R → ℝ) {B L D ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ p ∈ projections T, |f p| ≤ B)
    (hN : ∀ p ∈ projections T, ∀ q ∈ projections T,
      |f p - f q| ≤ L * ‖p - q‖ + 2 * D * ε)
    (C : ℕ → ℝ) (hc : ∀ n, 0 ≤ C n)
    (hfinite : IsCoboundedUnder (· ≥ ·) atTop C)
    (hfit : ∀ n, ∃ g : space T (v n) →L[ℝ] ℝ, ∀ x : space T (v n),
      (x : R) ∈ points T (v n) → |f x - g x| ≤ C n * ε) :
    ∃ φ : R →L[ℝ] ℝ, ‖φ‖ ≤ 2 * (B + liminf C atTop * ε) ∧
      (∀ p ∈ ⋃ n, points T n, |f p - φ p| ≤ liminf C atTop * ε) ∧
      ∀ p ∈ projections T, |f p - φ p| ≤ (liminf C atTop + 2 * D) * ε := by
  have hs : (⋃ n, points T n) ⊆ projections T := by
    intro p hp
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hp
    exact ⟨subset_closure (Set.mem_iUnion.mpr ⟨n,hn.1⟩),hn.2⟩
  have hu' : (⋃ n, points T (v n)) = ⋃ k, points T k := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n => Set.subset_iUnion _ (v n)
    · intro p hp
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hp
      obtain ⟨n,hn⟩ := hu k
      exact Set.mem_iUnion.mpr ⟨n,nested T hn hk.1,hk.2⟩
  have hd := dense T
  rw [← hu'] at hd hs ⊢
  exact uhf_norm_closure (fun n => space T (v n)) (fun n => points T (v n))
    (fun _ _ h _ hp => ⟨nested T (hv h) hp.1,hp.2⟩) (fun n => points_space T (v n))
    (fun n => spectral T (v n)) f _ hd hB hε (fun p hp => hf p (hs hp)) (fun p hp q hq => hN p hp q (hs hq))
    C hc hfinite hfit

theorem fit (T : Chain R) (f : R → ℝ) {B L D ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ p ∈ projections T, |f p| ≤ B)
    (hN : ∀ p ∈ projections T, ∀ q ∈ projections T,
      |f p - f q| ≤ L * ‖p - q‖ + 2 * D * ε)
    (C : ℕ → ℝ) (hc : ∀ n, 0 ≤ C n)
    (hfinite : IsCoboundedUnder (· ≥ ·) atTop C)
    (hfit : ∀ n, ∃ g : space T n →L[ℝ] ℝ, ∀ x : space T n,
      (x : R) ∈ points T n → |f x - g x| ≤ C n * ε) :
    ∃ φ : R →L[ℝ] ℝ, ‖φ‖ ≤ 2 * (B + liminf C atTop * ε) ∧
      (∀ p ∈ ⋃ n, points T n, |f p - φ p| ≤ liminf C atTop * ε) ∧
      ∀ p ∈ projections T, |f p - φ p| ≤ (liminf C atTop + 2 * D) * ε :=
  fit_cofinal T id monotone_id (fun k => ⟨k,le_rfl⟩) f hB hε hf hN C hc hfinite hfit

theorem units_sum (k : ℕ) :
    (∑ i : Fin (2^k), stdBasisMatrix i i (1 : ℂ)) = 1 := by
  ext i j
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · simp [stdBasisMatrix,Matrix.one_apply]
  · intro b _ h
    simp [stdBasisMatrix,h]
  · simp

omit [Nontrivial R] in
theorem units_trace (τ : R →L[ℝ] ℝ) (h1 : τ 1 = 1) (hτ : ∀ x y, τ (x*y) = τ (y*x))
    {k : ℕ} (f : Block k →⋆ₐ[ℂ] R) (i : Fin (2^k)) :
    τ (f (stdBasisMatrix i i 1)) = 1 / (2 : ℝ)^k := by
  have he (j : Fin (2^k)) :
      τ (f (stdBasisMatrix j j 1)) = τ (f (stdBasisMatrix i i 1)) := by
    have h := hτ (f (stdBasisMatrix j i 1)) (f (stdBasisMatrix i j 1))
    simpa only [← map_mul, StdBasisMatrix.mul_same, one_mul] using h
  have h := congrArg (fun a => τ (f a)) (units_sum k)
  simp only [map_sum,he,map_one,h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact h)

omit [Nontrivial R] in
theorem hermitian_trace (τ : R →L[ℝ] ℝ) (h1 : τ 1 = 1) (hτ : ∀ x y, τ (x*y) = τ (y*x))
    {k : ℕ} (f : Block k →⋆ₐ[ℂ] R) {a : Block k} (ha : a.IsHermitian) :
    τ (f a) = a.trace.re / (2 : ℝ)^k := by
  let e (i : Fin (2^k)) : Block k := stdBasisMatrix i i 1
  have hd (i : Fin (2^k)) : e i * a * e i = (a i i).re • e i := by
    have h : ((a i i).re : ℂ) = a i i := by
      have h' := congrArg (fun x : Block k => x i i) ha.eq
      simp only [conjTranspose_apply, Complex.star_def] at h'
      exact Complex.conj_eq_iff_re.mp h'
    unfold e
    rw [StdBasisMatrix.stdBasisMatrix_mul_mul_stdBasisMatrix, one_mul, mul_one,
      smul_stdBasisMatrix, Complex.real_smul, mul_one, h]
  have he (i : Fin (2^k)) : τ (f (e i * a)) = (a i i).re / (2 : ℝ)^k := by
    have hh := hτ (f (e i * a)) (f (e i))
    rw [← map_mul, hd, real_map, map_smul, smul_eq_mul, ← map_mul, ← mul_assoc,
      show e i * e i = e i by simp [e], units_trace τ h1 hτ f i] at hh
    rw [← hh,mul_one_div]
  calc
    τ (f a) = τ (f ((∑ i, e i) * a)) := by rw [show ∑ i, e i = 1 from units_sum k,one_mul]
    _ = _ := by simp only [Finset.sum_mul,map_sum,he,trace,diag_apply,Complex.re_sum,
      Finset.sum_div]

theorem dyadic (T : Chain R) (τ : R →L[ℝ] ℝ) (h1 : τ 1 = 1)
    (hτ : ∀ x y, τ (x*y) = τ (y*x)) {p : R} (hp : p ∈ projections T) :
    DyadicTrace (τ p) := by
  apply dyadic_of_closure τ hτ _ _ hp.2 (dense T hp)
  intro q hq
  obtain ⟨k,⟨a,rfl⟩,ha⟩ := Set.mem_iUnion.mp hq
  have hh : a.IsHermitian := faithful (T.incl k) (by
    change T.incl k (star a) = _
    rw [map_star, ha.1.star_eq])
  have hi : a * a = a := faithful (T.incl k) (by rw [map_mul,ha.2])
  exact ⟨ha,k,a.rank,by rw [hermitian_trace τ h1 hτ _ hh,
    EMG.Compression.projection_trace_rank hh hi]⟩

theorem third_distance (T : Chain R) (τ : R →L[ℝ] ℝ) (h1 : τ 1 = 1)
    (hτ : ∀ x y, τ (x*y) = τ (y*x)) {p q : R} (hp : Projection p)
    (ht : τ p = 1/3) (hq : q ∈ projections T) : ‖p - q‖ = 1 :=
  non_dyadic_obstruction τ hτ hp hq.2 (by rw [ht]; exact one_third_not_dyadic)
    (dyadic T τ h1 hτ hq)

/-- The standard unital inclusions, independent of the ambient representation. -/
noncomputable def step (k : ℕ) : Block k →⋆ₐ[ℂ] Block (k+1) where
  toFun a := tensor a 1
  map_one' := tensor_one k
  map_zero' := by unfold tensor; rw [zero_kronecker,map_zero]
  map_add' a b := by unfold tensor; rw [add_kronecker,map_add]
  map_mul' a b := by rw [tensor_mul,one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    unfold tensor
    rw [smul_kronecker, one_kronecker_one,map_smul,map_one]
  map_star' a := by rw [tensor_star,star_one]

theorem step_injective (k : ℕ) : Function.Injective (step k) :=
  (step k).toAlgHom.toRingHom.injective

theorem step_trace (k : ℕ) (a : Block k) :
    ((step k a).trace).re / 2^(k+1) = a.trace.re / 2^k := by
  have he : (step k a).trace = (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
    change (reindex (pair k) (pair k) (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = _
    exact Fintype.sum_equiv (pair k).symm _ _ (fun _ => rfl)
  rw [he,trace_kronecker,trace_one,Fintype.card_fin]
  norm_num [pow_succ]
  field_simp
  ring

end EMG.Tower
