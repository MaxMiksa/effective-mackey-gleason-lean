import EffectiveMackeyGleason.Pricing

noncomputable section
namespace EMG.Sync
open Pricing
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def potential (h : I → ℝ) (l : List (ℝ × I)) :=
  (l.map fun a => |a.1| * h a.2).sum

def replace (b : I → List (ℝ × I)) (l : List (ℝ × I)) :=
  l.flatMap (fun a => scale a.1 (b a.2))

theorem mass (b : I → List (ℝ × I)) (hb : ∀ i, size (b i) ≤ 1) (l : List (ℝ × I)) :
    size (replace b l) ≤ size l := by
  induction l with
  | nil => simp [replace,size]
  | cons a l ih =>
    have h := (scaling (fun _ => 0) (fun _ => (0:ℝ)) (b a.2) a.1).2.1
    change size (scale a.1 (b a.2) ++ replace b l) ≤ |a.1| + size l
    rw [show ∀ u v : List (ℝ × I), size (u ++ v) = size u + size v from
      fun u v => by simp [size],h]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hb _)) ih

theorem flatten (p : I → X) (f : I → ℝ) (b : I → List (ℝ × I)) (l : List (ℝ × I)) :
    vec p (replace b l) = vec (fun i => vec p (b i)) l ∧
    value f (replace b l) = value (fun i => value f (b i)) l := by
  induction l with
  | nil => simp [replace,vec,value]
  | cons a l ih =>
    have m := scaling f p (b a.2) a.1
    change vec p (scale a.1 (b a.2) ++ replace b l) = _ ∧
      value f (scale a.1 (b a.2) ++ replace b l) = _
    simp only [vec,value,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at m ih ⊢
    rw [m.2.2,ih.1,m.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem resultant (p p' : I → X) (D : X →L[ℝ] X) {r : ℝ}
    (hd : ‖D‖ ≤ 1) (err : ∀ i, ‖p' i - D (p i)‖ ≤ r) (l : List (ℝ × I)) :
    ‖vec p' l‖ ≤ ‖vec p l‖ + r * size l := by
  have h : ‖vec p' l - D (vec p l)‖ ≤ r * size l := by
    induction l with
    | nil => simp [size,vec]
    | cons a l ih =>
      change ‖a.1 • p' a.2 + vec p' l - D (a.1 • p a.2 + vec p l)‖ ≤ r * (|a.1|+size l)
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,mul_add,mul_comm r |a.1|]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (err _) (abs_nonneg _)
  have k := D.le_of_opNorm_le hd (vec p l)
  rw [one_mul] at k
  linarith [norm_sub_norm_le (vec p' l) (D (vec p l))]

theorem cost (p : I → X) (f g : I → ℝ) (L : X →L[ℝ] ℝ) {u v : ℝ}
    (hl : ‖L‖ ≤ u) (h : ∀ i, |f i - g i - L (p i)| ≤ v) (l : List (ℝ × I)) :
    |value f l| ≤ |value g l| + v * size l + u * ‖vec p l‖ := by
  have eq : value (fun i => f i - g i - L (p i)) l =
      value f l - value g l - L (vec p l) := by
    induction l with
    | nil => simp [value,vec]
    | cons a l ih =>
      simp only [value,vec,List.map_cons,List.sum_cons,map_add,map_smul,smul_eq_mul] at ih ⊢
      rw [ih]
      ring
  have e := bound _ h l
  rw [eq] at e
  have n := L.le_of_opNorm_le hl (vec p l)
  rw [Real.norm_eq_abs] at n
  exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1,(abs_le.mp n).1,neg_le_abs (value g l)],
    by linarith [(abs_le.mp e).2,(abs_le.mp n).2,le_abs_self (value g l)]⟩

def ratio : ℝ := 87301/100000

/-- The same cut and odd fit serve the entire input list. The invariant
records commutation with earlier coordinate cuts. -/
structure Plan (p : I → X) (f : I → ℝ) (N : ℕ) (weight L a z t r : ℝ) where
  h : I → ℝ
  start : ∀ i, h i ≤ weight/2
  good : ℕ → List (ℝ × I) → Prop
  init : ∀ l, good 0 l
  step : ∀ j < N, ∀ l, good j l → size l ≤ 1 →
    ∃ (b : I → List (ℝ × I)) (D : X →L[ℝ] X) (φ : X →L[ℝ] ℝ),
      (∀ i, size (b i) ≤ 1) ∧ ‖D‖ ≤ 1 ∧ (∀ i, ‖vec p (b i) - D (p i)‖ ≤ r) ∧
      ‖φ‖ ≤ L ∧ (∀ i, |f i - value f (b i) - φ (p i)| ≤ a + z*r) ∧
      potential h (replace b l) ≤ ratio * potential h l + 2*weight*r ∧
      good (j+1) (replace b l)
  finish : ∃ ψ : X →L[ℝ] ℝ, ‖ψ‖ ≤ L ∧
    ∀ l, good N l → ∀ i, (∃ c, (c,i) ∈ l) → |f i - ψ (p i)| ≤ 2.02*h i + t

variable {p : I → X} {f : I → ℝ} {N : ℕ} {weight L a z t r : ℝ}

theorem terminal (s : Plan p f N weight L a z t r) (l : List (ℝ × I)) (hl : s.good N l) :
    |value f l| ≤ 2.02 * potential s.h l + t * size l + L * ‖vec p l‖ := by
  obtain ⟨ψ,b,h⟩ := s.finish
  have aux (u : List (ℝ × I)) (hu : ∀ x ∈ u, x ∈ l) :
      |value f u - ψ (vec p u)| ≤ 2.02 * potential s.h u + t * size u := by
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

theorem iterate (s : Plan p f N weight L a z t r)
    (hl : 0 ≤ L) (hw : 0 ≤ weight) (ha : 0 ≤ a) (hz : 0 ≤ z) (ht : 0 ≤ t)
    {δ : ℝ} (hr : 0 ≤ r) (hrδ : r ≤ δ) (l : List (ℝ × I))
    (sm : size l ≤ 1) (v : ‖vec p l‖ ≤ δ) :
    |value f l| ≤ N*a + 2.02*ratio^N*weight/2 + t +
      (N*(z+L*(N+1)) + 4.04*N*weight+L*(N+1))*δ := by
  have hp : 0 ≤ ratio := by norm_num [ratio]
  have hδ := hr.trans hrδ
  have go (j : ℕ) (hj : j ≤ N) :
      ∃ u, s.good j u ∧ size u ≤ 1 ∧ ‖vec p u‖ ≤ (j+1:ℝ)*δ ∧
        potential s.h u ≤ ratio^j*weight/2 + 2*j*weight*δ ∧
        |value f l| ≤ |value f u| + j*(a + (z+L*(N+1))*δ) := by
    induction j with
    | zero =>
      refine ⟨l,s.init l,sm,by simpa using v,?_,by simp⟩
      have k : potential s.h l ≤ size l * (weight/2) := by
        clear sm v
        induction l with
        | nil => simp [size,potential]
        | cons x l ih =>
          simp only [size,potential,List.map_cons,List.sum_cons] at ih ⊢
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (s.start _) (abs_nonneg _)) ih
      simpa using k.trans (mul_le_of_le_one_left (by positivity) sm)
    | succ j ih =>
      obtain ⟨u,hu,ms,vs,ps,us⟩ := ih (by omega)
      obtain ⟨b,D,φ,m,d,e,c,k,q,g⟩ := s.step j hj u hu ms
      refine ⟨replace b u,g,(mass b m u).trans ms,?_,?_,?_⟩
      · rw [(flatten p f b u).1]
        have tt := resultant p _ D d e u
        push_cast
        linarith [mul_le_of_le_one_right hr ms]
      · rw [pow_succ]
        push_cast
        have jj := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (mul_nonneg hw hδ)
        have kr := mul_le_mul_of_nonneg_left hrδ hw
        have pr := mul_le_mul_of_nonneg_left ps hp
        unfold ratio at q pr ⊢
        linarith only [q,pr,jj,kr]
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

end EMG.Sync
