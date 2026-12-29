import EffectiveMackeyGleason.RealizeSpectral
import EffectiveMackeyGleason.MatrixTrace

noncomputable section
namespace EMG.Realize
open Matrix Finset Compression
open scoped Matrix.L2OpNorm

variable {n : ℕ}

def emptyPoint (n : ℕ) : Point n := ⟨0, by simp [IsHermitian], by simp⟩
def full (n : ℕ) : Point n := ⟨1, by simp [IsHermitian], by simp⟩
def other (p : Point n) : Point n :=
  ⟨1-p.val, by simp [IsHermitian,p.property.1.eq], complement_idempotent p.property.2⟩

def Split (p q r : Point n) := p.val*q.val = 0 ∧ p.val+q.val = r.val

theorem orth_rev {p q : Point n} (e : p.val*q.val = 0) : q.val*p.val = 0 := by
  simpa only [conjTranspose_mul,p.property.1.eq,q.property.1.eq,conjTranspose_zero]
    using congrArg Matrix.conjTranspose e

def combine (p q : Point n) (e : p.val*q.val = 0) : Point n :=
  ⟨p.val+q.val,p.property.1.add q.property.1,by
    rw [add_mul,mul_add,mul_add,p.property.2,q.property.2,e,orth_rev e,add_zero,zero_add]⟩

theorem split_other (p : Point n) : Split p (other p) (full n) := by
  simp [Split,other,full,mul_sub,p.property.2]

theorem split_left (p : Point n) : Split (emptyPoint n) p p := by
  simp [Split,emptyPoint]

theorem split_right (p : Point n) : Split p (emptyPoint n) p := by
  simp [Split,emptyPoint]

theorem split_mass {p q r : Point n} (e : Split p q r) :
    matrixMean r.val = matrixMean p.val + matrixMean q.val := by
  simp [matrixMean,← e.2,add_div]

theorem rank_trace (p : Point n) : p.val.trace.re = p.val.rank :=
  projection_trace_rank p.property.1 p.property.2

theorem calc_mul (u : unitary (Space n)) (f g : Fin n → ℝ) :
    calcReal u f * calcReal u g = calcReal u (f*g) := by
  change functional u (fun i => (f i : ℂ)) * functional u (fun i => (g i : ℂ)) =
    functional u (fun i => ((f*g) i : ℂ))
  rw [← map_mul]
  congr 1
  funext i
  simp

theorem split_rank (p : Point n) (k : ℕ) (h : k ≤ p.val.rank) :
    ∃ a b : Point n, Split a b p ∧ a.val.rank = k := by
  classical
  let hp := p.property.1
  let u := hp.eigenvectorUnitary
  let d := hp.eigenvalues
  have hd (i : Fin n) : d i = 0 ∨ d i = 1 := by
    have q := spectral_square_diag hp
    dsimp only at q
    rw [p.property.2,hp.star_mul_self_mul_eq_diagonal] at q
    have e : (d i : ℂ) = d i * (d i : ℂ) := congrFun (diagonal_injective q) i
    rw [← Complex.ofReal_mul,Complex.ofReal_inj] at e
    exact or_iff_not_imp_left.mpr (fun a => mul_left_cancel₀ a (by rw [mul_one]; exact e.symm))
  rw [hp.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at h
  obtain ⟨s,hs,hk⟩ := Finset.exists_subset_card_eq h
  let f := fun i => if i ∈ s then (1:ℝ) else 0
  have one (i) (hi : i ∈ s) : d i = 1 :=
    (hd i).resolve_left (mem_filter.mp (hs hi)).2
  have hf (i) : f i = 0 ∨ f i = 1 := by unfold f; split <;> simp
  have hg (i) : (d-f) i = 0 ∨ (d-f) i = 1 := by
    by_cases hi : i ∈ s
    · simp [f,hi,one i hi]
    · simpa [f,hi] using hd i
  let a := indicator u f hf
  let b := indicator u (d-f) hg
  refine ⟨a,b,⟨?_,?_⟩,?_⟩
  · change calcReal u f * calcReal u (d-f) = 0
    have e : f*(d-f) = 0 := by
      funext i
      by_cases hi : i ∈ s
      · simp [f,hi,one i hi]
      · simp [f,hi]
    rw [calc_mul,e,map_zero]
  · change calcReal u f + calcReal u (d-f) = _
    rw [← map_add,add_sub_cancel,spectral_rep]
  · have e : (a.val.rank : ℝ) = k := by
      rw [← rank_trace]
      change (calcReal u f).trace.re = _
      rw [calc_trace]
      simp [f,hk]
    exact_mod_cast e

theorem orth_sub {p q a b : Point n} (h : Split a b q) (e : p.val*q.val = 0) :
    p.val*a.val = 0 ∧ p.val*b.val = 0 := by
  have l : q.val*a.val = a.val := by
    rw [← h.2,add_mul,a.property.2,orth_rev h.1,add_zero]
  have r : q.val*b.val = b.val := by
    rw [← h.2,add_mul,b.property.2,h.1,zero_add]
  exact ⟨by rw [← l,← Matrix.mul_assoc,e,zero_mul],
    by rw [← r,← Matrix.mul_assoc,e,zero_mul]⟩

theorem rank_mass {p q : Point n} (h : p.val.rank = q.val.rank) :
    matrixMean p.val = matrixMean q.val := by
  rw [matrixMean,matrixMean,rank_trace,rank_trace,h]

/-- Equal ranks can be arranged with disjoint ranges or with full join. -/
theorem comparison_pattern (p : Point n) :
    ∃ q b u c z t r : Point n,
      q.val.rank = p.val.rank ∧ Commute p.val q.val ∧ Split p b u ∧ Split c b q ∧
      (z = emptyPoint n ∨ z = full n) ∧
      (z = emptyPoint n ∧ t = u ∨ t = emptyPoint n ∧ z = u) ∧
      (t = emptyPoint n ∧ c = r ∨ c = emptyPoint n ∧ t = r) ∧
      matrixMean r.val = 2*matrixMean p.val - matrixMean z.val := by
  rcases le_total p.val.rank (other p).val.rank with h|h
  · obtain ⟨q,b,s,k⟩ := split_rank (other p) _ h
    have e := (orth_sub s (split_other p).1).1
    let u := combine p q e
    have j : Split p q u := ⟨e,rfl⟩
    refine ⟨q,q,u,emptyPoint n,emptyPoint n,u,u,k,?_,j,split_left _,Or.inl rfl,
      Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,?_⟩
    · exact e.trans (orth_rev e).symm
    rw [split_mass j,rank_mass k,two_mul]
    simp [emptyPoint,matrixMean]
  · obtain ⟨a,c,s,k⟩ := split_rank p _ h
    have e := orth_rev (orth_sub s (orth_rev (split_other p).1)).2
    let q := combine c (other p) e
    have j : Split c (other p) q := ⟨e,rfl⟩
    have eq : q.val.rank = p.val.rank := by
      have eq' : (q.val.rank : ℝ) = p.val.rank := by
        rw [← rank_trace,← rank_trace,← j.2,← s.2,trace_add,trace_add,
          Complex.add_re,Complex.add_re,rank_trace,rank_trace,rank_trace,k,add_comm]
      exact_mod_cast eq'
    refine ⟨q,other p,full n,c,full n,emptyPoint n,c,eq,?_,split_other p,j,Or.inr rfl,
      Or.inr ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
    · change p.val*q.val = q.val*p.val
      rw [← j.2,mul_add,add_mul,(split_other p).1,orth_rev (split_other p).1,
        ← s.2,add_mul,mul_add,s.1,orth_rev s.1,zero_add,add_zero]
    linarith only [split_mass (split_other p),split_mass j,rank_mass eq]

end EMG.Realize
