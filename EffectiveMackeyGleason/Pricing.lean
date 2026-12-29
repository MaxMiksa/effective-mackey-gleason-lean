import EffectiveMackeyGleason.Linearization
import EffectiveMackeyGleason.Fields

noncomputable section
namespace EMG.Pricing
open LinearMap
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def value (f : I → ℝ) (l : List (ℝ × I)) : ℝ := (l.map fun a => a.1 * f a.2).sum
def size (l : List (ℝ × I)) : ℝ := (l.map fun a => |a.1|).sum
def vec (p : I → X) (l : List (ℝ × I)) : X := (l.map fun a => a.1 • p a.2).sum
def scale (r : ℝ) (l : List (ℝ × I)) := l.map fun a => (r*a.1,a.2)

theorem scaling (f : I → ℝ) (p : I → X) (l : List (ℝ × I)) (c : ℝ) :
    value f (scale c l) = c * value f l ∧ size (scale c l) = |c| * size l ∧
      vec p (scale c l) = c • vec p l := by
  induction l with
  | nil => simp [value,vec,size,scale]
  | cons a l h =>
    simp only [value,vec,size,scale,List.map_cons,List.sum_cons] at *
    rw [h.1,h.2.1,h.2.2,abs_mul,mul_assoc,mul_add,mul_add,mul_smul,smul_add]
    exact ⟨rfl,rfl,rfl⟩

theorem size_pos (l : List (ℝ × I)) : 0 ≤ size l := by
  induction l with
  | nil => simp [size]
  | cons a l h => exact add_nonneg (abs_nonneg a.1) h

theorem bound (f : I → ℝ) {B : ℝ} (b : ∀ i, |f i| ≤ B) (l : List (ℝ × I)) :
    |value f l| ≤ B * size l := by
  induction l with
  | nil => simp [value,size]
  | cons a l h =>
    change |a.1*f a.2 + value f l| ≤ B * (|a.1| + size l)
    rw [mul_add,mul_comm B |a.1|]
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (b _) (abs_nonneg _)

variable (p : I → X) (f : I → ℝ) {D L : ℝ}

/-- A penalty for nonzero resultant gives a continuous separator of known norm. -/
theorem separator (hL : 0 ≤ L)
    (rel : ∀ l, |value f l| ≤ D * size l + L * ‖vec p l‖) :
    ∃ φ : X →L[ℝ] ℝ, ‖φ‖ ≤ L ∧ ∀ i, |f i - φ (p i)| ≤ D := by
  let price := fun l x => value f l + D * size l + L * ‖x - vec p l‖
  let C : ConvexCone ℝ (X × ℝ) :=
    { carrier := {z | ∃ l, price l z.1 ≤ z.2}
      smul_mem' := by
        rintro c hc ⟨x,t⟩ ⟨l,h⟩
        refine ⟨scale c l,?_⟩
        change price _ (c • x) ≤ c * t
        change price l x ≤ t at h
        have m := scaling f p l c
        unfold price at h ⊢
        rw [m.1,m.2.1,m.2.2,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
        convert mul_le_mul_of_nonneg_left h hc.le using 1
        ring
      add_mem' := by
        rintro ⟨x,t⟩ ⟨l,h⟩ ⟨y,u⟩ ⟨r,k⟩
        refine ⟨l ++ r,?_⟩
        change price (l ++ r) (x+y) ≤ t+u
        change price l x ≤ t at h
        change price r y ≤ u at k
        have hn := mul_le_mul_of_nonneg_left (norm_add_le (x-vec p l) (y-vec p r)) hL
        rw [show x-vec p l + (y-vec p r) = x+y-(vec p l+vec p r) by abel] at hn
        simp only [price,value,size,vec,List.map_append,List.sum_append] at h k hn ⊢
        linarith }
  let proj := (snd ℝ X ℝ).toPMap (ker (fst ℝ X ℝ))
  have pos : ∀ x : proj.domain, x.val ∈ C → 0 ≤ proj x := by
    rintro ⟨⟨x,t⟩,e⟩ ⟨l,h⟩
    change x = 0 at e
    subst x
    change price l 0 ≤ t at h
    unfold price at h
    rw [zero_sub,norm_neg] at h
    change 0 ≤ t
    linarith [(abs_le.mp (rel l)).1]
  have all : ∀ y : X × ℝ, ∃ x : proj.domain, (x : X × ℝ) + y ∈ C := by
    rintro ⟨x,t⟩
    refine ⟨⟨(0,price [] x - t),rfl⟩,[],?_⟩
    change price [] (0+x) ≤ price [] x - t + t
    simp
  obtain ⟨g,e,hg⟩ := riesz_extension C proj pos all
  have ge (t : ℝ) : g (0,t) = t := e ⟨(0,t),rfl⟩
  let a := -g.comp (inl ℝ X ℝ)
  have up (l) (x : X) : a x ≤ price l x := by
    change -g (x,0) ≤ _
    have u := hg (x,price l x) ⟨l,le_rfl⟩
    rw [show (x,price l x) = (x,0)+(0,price l x) by simp,map_add,ge] at u
    linarith
  have norm (x) : ‖a x‖ ≤ L*‖x‖ := by
    rw [Real.norm_eq_abs]
    have h := up [] (-x)
    have k := up [] x
    simp [price,value,vec,size] at h k
    exact abs_le.mpr ⟨by linarith,k⟩
  refine ⟨a.mkContinuous L norm,LinearMap.mkContinuous_norm_le _ hL _,fun i => ?_⟩
  change |f i - a (p i)| ≤ _
  have h := up [(1,i)] (p i)
  have k := up [(-1,i)] (-p i)
  simp [price,value,vec,size] at h k
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem local_separator {B δ : ℝ} (b : ∀ i, |f i| ≤ B) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (hδ : 0 < δ)
    (rel : ∀ l, size l ≤ 1 → ‖vec p l‖ ≤ δ → |value f l| ≤ D) :
    ∃ φ : X →L[ℝ] ℝ, ∀ i, |f i - φ (p i)| ≤ D := by
  suffices h : ∀ l, |value f l| ≤ D * size l + (B/δ) * ‖vec p l‖ by
    obtain ⟨φ,_,k⟩ := separator p f (div_nonneg hb hδ.le) h
    exact ⟨φ,k⟩
  intro l
  have t := size_pos l
  have s := bound f b l
  have n := mul_nonneg (div_nonneg hb hδ.le) (norm_nonneg (vec p l))
  rcases t.eq_or_lt with ht|ht
  · rw [← ht,mul_zero] at s ⊢
    linarith
  rcases le_total ‖vec p l‖ (δ * size l) with h|h
  · have a := scaling f p l (size l)⁻¹
    have z := rel (scale (size l)⁻¹ l)
      (by rw [a.2.1,abs_of_pos (inv_pos.mpr ht),inv_mul_cancel₀ ht.ne'])
      (by rw [a.2.2,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm];exact h)
    rw [a.1,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm] at z
    exact z.trans (le_add_of_nonneg_right n)
  · have z := mul_le_mul_of_nonneg_left h (div_nonneg hb hδ.le)
    rw [← mul_assoc,div_mul_cancel₀ _ hδ.ne'] at z
    exact s.trans (z.trans (le_add_of_nonneg_left (mul_nonneg hd ht.le)))

end EMG.Pricing
