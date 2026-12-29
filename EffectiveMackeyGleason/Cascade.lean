import EffectiveMackeyGleason.Elimination

noncomputable section
namespace EMG.Cascade
open Pricing Sync
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def product (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => q j * product q j

theorem product_pos {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (n : ℕ) :
    0 ≤ product q n := by
  induction n with
  | zero => simp [product]
  | succ j ih => exact mul_nonneg (hq _) ih

/- The potential changes twice in the final two rounds. The list invariant
keeps the same coordinate cuts on all small summands. -/
variable {q : ℕ → ℝ}
structure Path (q : ℕ → ℝ) (p : I → X) (f : I → ℝ) (N : ℕ) (weight L a z t r : ℝ) where
  h : ℕ → I → ℝ
  start : ∀ i, h 0 i ≤ weight/2
  good : ℕ → List (ℝ × I) → Prop
  init : ∀ l, good 0 l
  step : ∀ j < N, ∀ l, good j l → size l ≤ 1 →
    ∃ (b : I → List (ℝ × I)) (D : X →L[ℝ] X) (φ : X →L[ℝ] ℝ),
      (∀ i, size (b i) ≤ 1) ∧ ‖D‖ ≤ 1 ∧ (∀ i, ‖vec p (b i) - D (p i)‖ ≤ r) ∧
      ‖φ‖ ≤ L ∧ (∀ i, |f i - value f (b i) - φ (p i)| ≤ a + z*r) ∧
      potential (h (j+1)) (replace b l) ≤ q j * potential (h j) l + 2*weight*r ∧
      good (j+1) (replace b l)
  finish : ∃ ψ : X →L[ℝ] ℝ, ‖ψ‖ ≤ L ∧
    ∀ l, good N l → ∀ i, (∃ c, (c,i) ∈ l) → |f i - ψ (p i)| ≤ h N i + t

variable {p : I → X} {f : I → ℝ} {N : ℕ} {weight L a z t r : ℝ}

theorem terminal (s : Path q p f N weight L a z t r) (l : List (ℝ × I)) (hl : s.good N l) :
    |value f l| ≤ potential (s.h N) l + t * size l + L * ‖vec p l‖ := by
  obtain ⟨ψ,b,h⟩ := s.finish
  have aux (u : List (ℝ × I)) (hu : ∀ x ∈ u, x ∈ l) :
      |value f u - ψ (vec p u)| ≤ potential (s.h N) u + t * size u := by
    induction u with
    | nil => simp [value,vec,size,potential]
    | cons x u ih =>
      have k := mul_le_mul_of_nonneg_left (h l hl x.2 ⟨x.1,hu x (by simp)⟩) (abs_nonneg x.1)
      rw [← abs_mul] at k
      specialize ih (fun y hy => hu y (by simp [hy]))
      simp only [size,potential,value,vec,List.map_cons,List.sum_cons,map_add,map_smul,
        smul_eq_mul] at ih ⊢
      rw [add_sub_add_comm,← mul_sub]
      exact (abs_add_le _ _).trans (by linarith only [k,ih])
  have c := ψ.le_of_opNorm_le b (vec p l)
  rw [Real.norm_eq_abs] at c
  have z := abs_add_le (value f l - ψ (vec p l)) (ψ (vec p l))
  rw [sub_add_cancel] at z
  exact z.trans (add_le_add (aux l fun _ => id) c)

theorem iterate (s : Path q p f N weight L a z t r)
    (hq : ∀ j, q j ∈ Set.Icc (0:ℝ) 1) (hl : 0 ≤ L) (hw : 0 ≤ weight) (ha : 0 ≤ a) (hz : 0 ≤ z) (ht : 0 ≤ t)
    {δ : ℝ} (hr : 0 ≤ r) (hrδ : r ≤ δ) (l : List (ℝ × I))
    (sm : size l ≤ 1) (v : ‖vec p l‖ ≤ δ) :
    |value f l| ≤ N*a + product q N*weight/2 + t +
      (N*(z+L*(N+1)) + 2*N*weight+L*(N+1))*δ := by

  have hδ := hr.trans hrδ
  have go (j : ℕ) (hj : j ≤ N) :
      ∃ u, s.good j u ∧ size u ≤ 1 ∧ ‖vec p u‖ ≤ (j+1:ℝ)*δ ∧
        potential (s.h j) u ≤ product q j*weight/2 + 2*j*weight*δ ∧
        |value f l| ≤ |value f u| + j*(a + (z+L*(N+1))*δ) := by
    induction j with
    | zero =>
      refine ⟨l,s.init l,sm,by simpa using v,?_,by simp⟩
      have k : potential (s.h 0) l ≤ size l * (weight/2) := by
        clear sm v
        induction l with
        | nil => simp [size,potential]
        | cons x l ih =>
          simp only [size,potential,List.map_cons,List.sum_cons] at ih ⊢
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (s.start _) (abs_nonneg _)) ih
      simpa [product] using k.trans (mul_le_of_le_one_left (by positivity) sm)
    | succ j ih =>
      obtain ⟨u,hu,ms,vs,ps,us⟩ := ih (by omega)
      obtain ⟨b,D,φ,m,d,e,c,k,qb,g⟩ := s.step j hj u hu ms
      refine ⟨replace b u,g,(Sync.mass b m u).trans ms,?_,?_,?_⟩
      · rw [(flatten p f b u).1]
        have tt := resultant p _ D d e u
        push_cast
        linarith [mul_le_of_le_one_right hr ms]
      · rw [product]
        push_cast
        have jj := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (mul_nonneg hw hδ)
        have kr := mul_le_mul_of_nonneg_left hrδ hw
        have pr := mul_le_mul_of_nonneg_left ps (hq j).1
        have hh := mul_le_of_le_one_left jj (hq j).2
        linarith only [qb,pr,hh,kr]
      · rw [(flatten p f b u).2]
        have cc := cost p f _ φ c k u
        have jr : (j:ℝ) ≤ N := by exact_mod_cast (show j ≤ N by omega)
        have orr := vs.trans (mul_le_mul_of_nonneg_right (add_le_add_right jr 1) hδ)
        push_cast
        linarith only [us,cc,mul_le_of_le_one_right (show 0 ≤ a+z*r by positivity) ms,
          mul_le_mul_of_nonneg_left hrδ hz,mul_le_mul_of_nonneg_left orr hl]
  obtain ⟨u,hu,ms,vs,ps,us⟩ := go N le_rfl
  linarith only [us,terminal s u hu,mul_le_of_le_one_right ht ms,
    mul_le_mul_of_nonneg_left vs hl,ps]

variable {w d : ℝ}
def Flexible (q : ℕ → ℝ) (p : I → X) (f : I → ℝ) (N : ℕ) (w a t : ℝ) :=
  ∃ L z : ℝ, 0 ≤ L ∧ 0 ≤ z ∧ ∀ δ : ℝ, 0 < δ →
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ δ ∧ Nonempty (Path q p f N w L a z t r)

theorem distance (hq : ∀ j, q j ∈ Set.Icc (0:ℝ) 1) (best : Lower p f d) {B : ℝ} (hd : 0 ≤ B) (b : ∀ i, |f i| ≤ B)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (ht : 0 ≤ t) (m : Flexible q p f N w a t) :
    d ≤ N*a+product q N*w/2+t := by
  obtain ⟨L,z,hl,hz,k⟩ := m
  let A : ℝ := N*a+product q N*w/2+t
  let B : ℝ := N*(z+L*(N+1)) + 2*N*w+L*(N+1)
  have hp := product_pos (q := q) (fun j => (hq j).1) N
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  by_contra! h
  change A < d at h
  let δ := (d-A)/(B+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨r,hr,hrδ,⟨s⟩⟩ := k δ hδ
  obtain ⟨φ,e⟩ := local_separator p f b hd
    (show 0 ≤ A+B*δ by positivity) hδ (fun l hl' v => iterate s hq hl hw ha hz ht hr hrδ l hl' v)
  have u : δ*(B+1) = d-A := div_mul_cancel₀ _ (by positivity)
  linarith only [best φ _ e,hδ,u]

end EMG.Cascade
