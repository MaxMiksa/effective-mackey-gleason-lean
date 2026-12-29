import EffectiveMackeyGleason.TrialCenter

noncomputable section
namespace EMG.Cascade
open Pricing OddFit Finset Final Sync
universe u
variable {I : Type u} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j : ℕ} {p : I → X} {f : I → ℝ} {b : Route} {ε L z d : ℝ}
    {C : Center b I}

def E (b : Route) := Final.odd (rows b)
def A : ℝ := 580
def priceStep (b : Route) := E b + A
def priceEnd (b : Route) := 2*priceStep b + 4*E b + 7*29 + 16 + 29 + 1

/-- All scalar trace tests are at single characters. Reflections and the
linear part of the odd correction are common to the entire finite list. -/
structure Trials (C : Center b I) (p : I → X) (f : I → ℝ) (ε L z : ℝ)
    (j m : ℕ) (l : List (ℝ × I)) (ok : List (ℝ × I) → Prop) where
  J : Type
  [fin : Fintype J]
  w : J → ℝ
  pos : ∀ a, 0 ≤ w a
  sum : ∑ a, w a = 1
  v : J → I → Fin m → I
  stable : ∀ a, ok (replace (fun i => children (v a i)) l)
  laws : ∀ i, (∃ c, (c,i) ∈ l) → ∀ y, Law b j m w (C.ev y (C.r i))
    (fun a => mean (fun k => C.ev y (C.H (j+1) (v a i k))))
  D : J → X →L[ℝ] X
  norm : ∀ a, ‖D a‖ ≤ 1
  mesh : ∀ a i, ‖mean (p ∘ v a i) - D a (p i)‖ ≤ 1/m
  flip : J → I → I
  linear : J → X →L[ℝ] ℝ
  bound : ∀ a, ‖linear a‖ ≤ L
  odd : ∀ a i, |(f i - f (flip a i))/2 - linear a (p i)| ≤ E b*ε
  even : ∀ a i, |(f i + f (flip a i))/2 - mean (f ∘ v a i)| ≤ A*ε + z/m

/-- The coherent terminal correction uses the binary digits of the same
center-valued trace as the trials, with a separate Boolean diagonal. -/
structure Program (C : Center b I) (p : I → X) (f : I → ℝ) (ε d : ℝ) where
  P : Type u
  comp : CornerPrice.Comparison P ε (E b) A
  unit : comp.mass comp.unit = C.fee 1
  best : comp.d comp.unit ≤ d
  L : ℝ
  z : ℝ
  hl : 0 ≤ L
  hz : 0 ≤ z
  good : ℕ → List (ℝ × I) → Prop
  init : ∀ l, good 0 l
  trials : ∀ j < depth b, ∀ m : ℕ, 0 < m → ∀ l, good j l → size l ≤ 1 →
    Nonempty (Trials C p f ε L z j m l (good (j+1)))
  trace : X →L[ℝ] C.Z
  agrees : ∀ i, trace (p i) = C.r i
  ν : C.Z →L[ℝ] ℝ
  diagonal : X →L[ℝ] ℝ
  terminal : ∀ l, good (depth b) l → ∀ i, (∃ c, (c,i) ∈ l) →
    ∃ (large small : ℝ) (β : ℕ → C.Z),
      |f i-large-small| ≤ ε ∧ |small-diagonal (p i)| ≤ 29*ε ∧
      HasSum (fun n => CornerPrice.weight n • β n) (C.r i) ∧
      ∀ n, CornerPrice.Digit comp C.fee ν large (C.r i) (β n)

variable (s : Program C p f ε d)
include s

theorem path {m : ℕ} (hm : 0 < m) :
    Nonempty (Path (rate b) p f (depth b) (C.fee 1)
      (s.L+‖s.ν.comp s.trace+s.diagonal‖) (priceStep b*ε) s.z (priceEnd b*ε) (1/m)) := by
  refine ⟨⟨heat C,start C,s.good,s.init,?_,?_⟩⟩
  · intro j hj l ok sm
    obtain ⟨t⟩ := s.trials j hj m hm l ok sm
    letI := t.fin
    obtain ⟨a,ha⟩ := select l (heat C j) (heat C (j+1)) (rate b j) t.v t.pos t.sum
      (fun i hi => expected C hj hm t.pos t.sum i (fun a => t.v a i) (t.laws i hi)) sm
      (weight_pos C)
    refine ⟨fun i => children (t.v a i),t.D a,t.linear a,
      fun i => (children_mass hm _).le,t.norm a,?_,
      (t.bound a).trans (le_add_of_nonneg_right (norm_nonneg _)),?_,ha,t.stable a⟩
    · intro i; rw [children_vec]; exact t.mesh a i
    · intro i
      rw [children_value,priceStep,mul_one_div]
      have o := abs_le.mp (t.odd a i)
      have e := abs_le.mp (t.even a i)
      exact abs_le.mpr ⟨by linarith only [o.1,e.1],by linarith only [o.2,e.2]⟩
  · refine ⟨s.ν.comp s.trace+s.diagonal,le_add_of_nonneg_left s.hl,?_⟩
    intro l ok i hi
    obtain ⟨g,u,β,h,k,dig,hb⟩ := s.terminal l ok i hi
    have a := CornerPrice.binary_bound s.comp C.fee s.ν dig hb
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,s.agrees,finish]
    unfold priceEnd priceStep
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,(abs_le.mp k).1,(abs_le.mp h).1],
      by linarith only [(abs_le.mp a).2,(abs_le.mp k).2,(abs_le.mp h).2]⟩

theorem flexible : Flexible (rate b) p f (depth b) (C.fee 1) (priceStep b*ε) (priceEnd b*ε) := by
  refine ⟨s.L+‖s.ν.comp s.trace+s.diagonal‖,s.z,add_nonneg s.hl (norm_nonneg _),s.hz,?_⟩
  intro δ hd
  obtain ⟨m,k⟩ := exists_nat_gt (1/δ)
  have hp := (show (0:ℝ) < 1/δ by positivity).trans k
  have hm : 0 < m := by exact_mod_cast hp
  refine ⟨1/m,by positivity,?_,path s hm⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact ((div_lt_iff₀ hd).mp k).le

theorem recursion (he : 0 ≤ ε) (best : Lower p f d) {B : ℝ} (hb : 0 ≤ B)
    (bd : ∀ i, |f i| ≤ B) :
    d ≤ depth b * (priceStep b*ε) + product (rate b) (depth b)*(2*d+116*ε)/2 + priceEnd b*ε := by
  have a : 0 ≤ E b := by unfold E Final.odd; rw [row_costs.2.1]; positivity
  have h : 0 ≤ priceStep b := by unfold priceStep A; positivity
  have k := distance (range_rate b) best hb bd (weight_pos C) (mul_nonneg h he)
    (show 0 ≤ priceEnd b*ε by unfold priceEnd; positivity) (flexible s)
  have m : C.fee 1 ≤ 2*d+116*ε := by
    rw [← s.unit]
    linarith [CornerPrice.mass_bound s.comp,s.best]
  exact k.trans (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m
      (product_pos (q:=rate b) (fun j => (range_rate b j).1) _)) (by norm_num))) le_rfl)

def cost (b : Route) :=
  (depth b * priceStep b + priceEnd b + 58*product (rate b) (depth b)) /
    (1-product (rate b) (depth b))

theorem absorption (he : 0 ≤ ε) (best : Lower p f d) {B : ℝ} (hb : 0 ≤ B)
    (bd : ∀ i, |f i| ≤ B) : d ≤ cost b*ε := by
  have u := recursion s he best hb bd
  rw [cost,div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr (discount b))).mpr
  linarith only [u]

end EMG.Cascade
