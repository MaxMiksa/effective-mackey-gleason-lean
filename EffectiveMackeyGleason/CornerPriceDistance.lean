import EffectiveMackeyGleason.CornerPrice
import EffectiveMackeyGleason.Pricing

/-! Half-oscillation, attainment and the balanced table criterion. -/
noncomputable section
namespace EMG.CornerPrice
open Pricing

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : X → Prop} {μ : X → ℝ} {d b ε B : ℝ}

/-- An affine fit is equivalent to a bound on all residual differences. -/
def Spread (S : X → Prop) (μ : X → ℝ) (φ : X →L[ℝ] ℝ) (d : ℝ) :=
  ∀ x, S x → ∀ y, S y → μ x - φ x - (μ y - φ y) ≤ 2 * d

structure Best (S : X → Prop) (μ : X → ℝ) (d : ℝ) where
  φ : X →L[ℝ] ℝ
  hit : Spread S μ φ d
  least : ∀ ψ t, Spread S μ ψ t → d ≤ t

theorem midpoint {φ : X →L[ℝ] ℝ} (z : S 0) :
    Spread S μ φ d ↔ ∃ c : ℝ, ∀ x, S x → |μ x - φ x - c| ≤ d := by
  constructor
  · intro h
    let T := (fun x => μ x - φ x) '' {x | S x}
    have hb : BddAbove T := by
      refine ⟨μ 0 - φ 0 + 2 * d,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      change μ x - φ x ≤ _
      linarith [h x hx 0 z]
    refine ⟨sSup T - d,fun x hx => abs_le.mpr ⟨?_,?_⟩⟩
    · have hu : sSup T ≤ μ x - φ x + 2 * d := by
        refine csSup_le ⟨_,0,z,rfl⟩ ?_
        rintro _ ⟨y,hy,rfl⟩
        change μ y - φ y ≤ _
        linarith [h y hy x hx]
      linarith
    · have := le_csSup hb (show μ x - φ x ∈ T from ⟨x,hx,rfl⟩)
      linarith
  · rintro ⟨c,hc⟩ x hx y hy
    linarith [(abs_le.mp (hc x hx)).2, (abs_le.mp (hc y hy)).1]

def residual_best (h : Best S μ d) : Best S (fun x => μ x - h.φ x) d := by
  refine ⟨0,?_,?_⟩
  · simpa [Spread] using h.hit
  · intro ψ t ht
    apply h.least (h.φ + ψ)
    intro x hx y hy
    simp only [ContinuousLinearMap.add_apply]
    linarith [ht x hx y hy]

theorem uniform_lower (h : Best S μ d) {ψ : X →L[ℝ] ℝ}
    (e : ∀ x, S x → |μ x - ψ x| ≤ b) : d ≤ b := by
  apply h.least ψ
  intro x hx y hy
  linarith [(abs_le.mp (e x hx)).2,(abs_le.mp (e y hy)).1]

def box (S : X → Prop) (μ : X → ℝ) (B : ℝ) : Set (ℝ × (X → ℝ)) :=
  (Set.Icc 0 B ×ˢ {g | ∀ x, g x ∈ Set.Icc (-(6*B*‖x‖)) (6*B*‖x‖)}) ∩
  ({z | ∀ x y, z.2 (x+y) = z.2 x + z.2 y} ∩
   {z | ∀ (t : ℝ) x, z.2 (t • x) = t * z.2 x} ∩
   {z | ∀ x, S x → ∀ y, S y → μ x - z.2 x - (μ y - z.2 y) ≤ 2 * z.1})

theorem compact_box : IsCompact (box S μ B) := by
  apply (isCompact_Icc.prod (isCompact_pi_infinite (fun _ => isCompact_Icc))).inter_right
  simp only [Set.setOf_forall]
  have ev (x : X) : Continuous (fun z : ℝ × (X → ℝ) => z.2 x) :=
    (continuous_apply x).comp continuous_snd
  exact ((isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (ev _) ((ev x).add (ev y))).inter
    (isClosed_iInter fun t => isClosed_iInter fun x =>
      isClosed_eq (ev _) (continuous_const.mul (ev x)))).inter
    (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le ((continuous_const.sub (ev x)).sub
        (continuous_const.sub (ev y))) (continuous_const.mul continuous_fst))

variable {M : Spectrum X}

theorem box_mem (data : Data M μ B ε) {φ : X →L[ℝ] ℝ}
    (h : Spread M.proj μ φ d) (hd : d ≤ B) : (d,⇑φ) ∈ box M.proj μ B := by
  have hp : 0 ≤ d := by linarith [h 0 M.zero 0 M.zero]
  have fit : Fits M μ φ (2 * d) := by
    intro x hx
    have a := h x hx 0 M.zero
    have b := h 0 M.zero x hx
    simp only [data.zero,map_zero] at a b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hn : ‖φ‖ ≤ 6 * B := (fit_norm data (by linarith) fit).trans (by linarith)
  refine ⟨⟨⟨hp,hd⟩,?_⟩,⟨fun x y => map_add φ x y,fun t x => map_smul φ t x⟩,h⟩
  intro x
  have k := (φ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg x))
  rw [Real.norm_eq_abs] at k
  exact abs_le.mp k

theorem attain (data : Data M μ B ε) : ∃ d, Nonempty (Best M.proj μ d) := by
  have h : Spread M.proj μ 0 B := by
    intro x hx y hy
    simp only [ContinuousLinearMap.zero_apply]
    linarith [(abs_le.mp (data.bound x hx)).2,(abs_le.mp (data.bound y hy)).1]
  obtain ⟨⟨r,g⟩,hz,hm⟩ := compact_box.exists_isMinOn
    ⟨_,box_mem data h le_rfl⟩ continuous_fst.continuousOn
  let L : X →ₗ[ℝ] ℝ := {toFun := g, map_add' := hz.2.1.1, map_smul' := hz.2.1.2}
  have hb (x : X) : ‖L x‖ ≤ 6 * B * ‖x‖ := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (hz.1.2 x)
  refine ⟨r,⟨⟨L.mkContinuous _ hb,hz.2.2,?_⟩⟩⟩
  intro ψ t ht
  rcases le_total t B with k|k
  · exact hm (box_mem data ht k)
  · exact hz.1.1.2.trans k

/-- Replace one weighted pair by the two opposite half-weights. -/
def balance (l : List (ℝ × (I × I))) : List (ℝ × I) :=
  l.flatMap fun z => [(z.1 / 2,z.2.1),(-(z.1 / 2),z.2.2)]

theorem balanced (p : I → X) (f : I → ℝ) (l : List (ℝ × (I × I))) :
    value (fun _ => 1) (balance l) = 0 ∧ size (balance l) = size l ∧
    value f (balance l) = value (fun ij => (f ij.1 - f ij.2) / 2) l ∧
    vec p (balance l) = vec (fun ij => (1/2 : ℝ) • (p ij.1 - p ij.2)) l := by
  induction l with
  | nil => simp [balance,value,size,vec]
  | cons a l ih =>
    simp only [balance,value,size,vec,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons] at *
    rw [ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine ⟨by ring,by ring,by ring,?_⟩
    rw [smul_smul,smul_sub,neg_smul,show a.1 * (1/2) = a.1/2 by ring]
    abel

theorem table_lower {δ : ℝ} (best : Best S μ d) (bound : ∀ x, S x → |μ x| ≤ B)
    (hb : 0 ≤ B) (h : 0 ≤ b) (hd : 0 < δ)
    (test : ∀ l : List (ℝ × {x // S x}), value (fun _ => 1) l = 0 → size l ≤ 1 →
      ‖vec Subtype.val l‖ ≤ δ → |value (fun x : {x // S x} => μ x) l| ≤ b) : d ≤ b := by
  let J := {x // S x}
  let p : J × J → X := fun ij => (1/2 : ℝ) • (ij.1.val - ij.2.val)
  let f : J × J → ℝ := fun ij => (μ ij.1 - μ ij.2) / 2
  have bd : ∀ i, |f i| ≤ B := by
    intro i
    have a := abs_le.mp (bound _ i.1.property)
    have c := abs_le.mp (bound _ i.2.property)
    unfold f
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have rel (l : List (ℝ × (J × J))) (s : size l ≤ 1) (v : ‖vec p l‖ ≤ δ) :
      |value f l| ≤ b := by
    obtain ⟨k,m,u,w⟩ := balanced (fun i : J => i.val) (fun i : J => μ i) l
    rw [show value f l = _ from u.symm]
    exact test _ k (m.trans_le s) (by rw [w]; exact v)
  obtain ⟨φ,e⟩ := local_separator p f bd hb h hd rel
  apply best.least φ
  intro x hx y hy
  have k := (abs_le.mp (e (⟨x,hx⟩,⟨y,hy⟩))).2
  simp only [p,f,map_smul,map_sub,smul_eq_mul] at k
  linarith

theorem table_upper (best : Best S μ d) (z : S 0)
    (l : List (ℝ × {x // S x})) (hl : value (fun _ => 1) l = 0) :
    |value (fun x : {x // S x} => μ x) l| ≤ d * size l + ‖best.φ‖ * ‖vec Subtype.val l‖ := by
  obtain ⟨c,hc⟩ := (midpoint z).mp best.hit
  let f := fun x : {x // S x} => μ x - best.φ x - c
  have eq (t : List (ℝ × {x // S x})) :
      value (fun x : {x // S x} => μ x) t = value f t + best.φ (vec Subtype.val t) +
        c * value (fun _ => 1) t := by
    induction t with
    | nil => simp [value,vec]
    | cons a t ih =>
      simp only [value,vec,List.map_cons,List.sum_cons,map_add,map_smul,smul_eq_mul] at *
      rw [ih]
      rw [show f a.2 = μ a.2 - best.φ a.2 - c from rfl]
      ring
  rw [eq,hl,mul_zero,add_zero]
  refine (abs_add_le _ _).trans (add_le_add (bound f (fun i => hc _ i.property) l) ?_)
  simpa only [Real.norm_eq_abs] using best.φ.le_opNorm (vec Subtype.val l)

end EMG.CornerPrice
