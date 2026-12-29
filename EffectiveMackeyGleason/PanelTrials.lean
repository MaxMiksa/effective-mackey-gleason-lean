import EffectiveMackeyGleason.PanelExperiment
import EffectiveMackeyGleason.TailLocal
import EffectiveMackeyGleason.BandElimination

noncomputable section
namespace EMG.Panel
open Pricing OddFit Finset Sync
open EffectiveMackeyGleason.Joint
universe u
variable {I : Type u} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {m j : ℕ} {p : I → X} {f : I → ℝ} {ε L z d b : ℝ}
set_option maxHeartbeats 1000000

variable {C : Center I}

/-- One finite experiment, depending on the table. All test points see the
same chosen cut, linear correction and diagonal compression. -/
structure Trial (C : Center I) (p : I → X) (f : I → ℝ) (b ε L z c : ℝ)
    (j m : ℕ) (l : List (ℝ × I)) (ok : List (ℝ × I) → Prop) where
  J : Type
  [fin : Fintype J]
  w : J → ℝ
  pos : ∀ a, 0 ≤ w a
  sum : ∑ a, w a = 1
  v : J → I → Fin m → I
  stable : ∀ a, ok (replace (fun i => children (v a i)) l)
  spectral : ∀ i, (∃ t, (t,i) ∈ l) → ∀ y,
    Experiment w (fun a k => C.ev y (C.r (v a i k))) (C.ev y (C.r i)) c
  D : J → X →L[ℝ] X
  norm : ∀ a, ‖D a‖ ≤ 1
  mesh : ∀ a i, ‖mean (p ∘ v a i) - D a (p i)‖ ≤ c/m
  linear : J → X →L[ℝ] ℝ
  bound : ∀ a, ‖linear a‖ ≤ L
  S : Spectrum X
  g : X → ℝ
  B : ℝ
  data : Data S g B ε
  values : ∀ i, g (p i) = f i
  rows : J → Tail.Rows S g b ε
  linear_eq : ∀ a, linear a = ((rows a).row data).linear
  valid : ∀ a i, (rows a).valid (p i)
  blocks : ∀ a i, ∃ (o : FiveAxes.Orbit X) (n : ℕ) (R : ℝ), n ≤ 3 ∧ 0 ≤ R ∧
    3*R ≤ z*(c/m) ∧ FiveAxes.Reflections o (p i) ((rows a).T (p i)) ∧
    Tail.Union S g ε R m n o (p ∘ v a i)

theorem Trial.error {c : ℝ} {l : List (ℝ × I)} {ok : List (ℝ × I) → Prop}
    (t : Trial C p f b ε L z c j m l ok) (hm : 0 < m) (a : t.J) (i : I) :
    |f i-mean (f ∘ t.v a i)-t.linear a (p i)| ≤ (3*b+285)*ε + z*(c/m) := by
  obtain ⟨o,n,R,hn,hr,cap,ref,h⟩ := t.blocks a i
  have k := Tail.local_cost t.data (t.rows a) (t.valid a i) hm hn hr ref h
  have eq : t.g ∘ p ∘ t.v a i = f ∘ t.v a i := funext (fun _ => t.values _)
  rw [eq,t.values,← t.linear_eq] at k
  exact k.trans (add_le_add (by unfold Tail.price; apply le_of_eq;ring) cap)

/-- Only the last comparison uses four rows. The digit and trace on that
corner are independent of all seven earlier choices of cuts. -/
structure Program (C : Center I) (p : I → X) (f : I → ℝ) (b ε d : ℝ) where
  P : Type u
  comp : CornerPrice.Comparison P ε (4*b) 282
  unit : comp.mass comp.unit = C.fee 1
  best : comp.d comp.unit ≤ d
  L : ℝ
  z : ℝ
  c : ℝ
  hl : 0 ≤ L
  hz : 0 ≤ z
  hc : 0 < c
  good : ℕ → List (ℝ × I) → Prop
  init : ∀ l, good 0 l
  trials : ∀ j < 7, ∀ m : ℕ, 0 < m → ∀ l, good j l → size l ≤ 1 →
    Nonempty (Trial C p f b ε L z c j m l (good (j+1)))
  trace : X →L[ℝ] C.Z
  agrees : ∀ i, trace (p i) = C.r i
  ν : C.Z →L[ℝ] ℝ
  diagonal : X →L[ℝ] ℝ
  terminal : ∀ l, good 7 l → ∀ i, (∃ t, (t,i) ∈ l) →
    ∃ (large small : ℝ) (β : ℕ → C.Z),
      |f i-large-small| ≤ ε ∧ |small-diagonal (p i)| ≤ 29*ε ∧
      HasSum (fun n => CornerPrice.weight n • β n) (C.r i) ∧
      ∀ n, CornerPrice.Digit comp C.fee ν large (C.r i) (β n)

variable (s : Program C p f b ε d)
include s

theorem path (hm : 0 < m) :
    Nonempty (Cascade.Path (fun _ => 1) p f 7 (R7*C.fee 1)
      (s.L+‖s.ν.comp s.trace+s.diagonal‖) ((3*b+285)*ε) s.z ((24*b+813)*ε) (s.c/m)) := by
  refine ⟨⟨height C,start C,s.good,s.init,?_,?_⟩⟩
  · intro j hj l ok sm
    obtain ⟨t⟩ := s.trials j hj m hm l ok sm
    letI := t.fin
    obtain ⟨a,ha⟩ := Cascade.select l (height C j) (height C (j+1)) 1 t.v t.pos t.sum
      (fun i hi => expected C i (fun a => t.v a i) s.c (fun y =>
        decay hj hm (C.hr i y) t.pos t.sum (t.spectral i hi y))) sm
      (mul_nonneg s.hc.le (unit_pos C))
    rw [show 2*(s.c*(R7*C.fee 1))*(1/(m:ℝ)) = 2*(R7*C.fee 1)*(s.c/m) by ring] at ha
    refine ⟨fun i => children (t.v a i),t.D a,t.linear a,
      fun i => (children_mass hm _).le,t.norm a,?_,
      (t.bound a).trans (le_add_of_nonneg_right (norm_nonneg _)),?_,ha,t.stable a⟩
    · intro i; rw [children_vec]; exact t.mesh a i
    · intro i
      rw [children_value]
      exact t.error hm a i
  · refine ⟨s.ν.comp s.trace+s.diagonal,le_add_of_nonneg_left s.hl,?_⟩
    intro l ok i hi
    obtain ⟨g,u,β,h,k,dig,hb⟩ := s.terminal l ok i hi
    have a := CornerPrice.binary_bound s.comp C.fee s.ν dig hb
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,s.agrees]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,(abs_le.mp k).1,(abs_le.mp h).1,finish C i],
      by linarith only [(abs_le.mp a).2,(abs_le.mp k).2,(abs_le.mp h).2,finish C i]⟩

theorem flexible : Cascade.Flexible (fun _ => 1) p f 7 (R7*C.fee 1)
    ((3*b+285)*ε) ((24*b+813)*ε) := by
  refine ⟨s.L+‖s.ν.comp s.trace+s.diagonal‖,s.z,add_nonneg s.hl (norm_nonneg _),s.hz,?_⟩
  intro δ hd
  obtain ⟨m,k⟩ := exists_nat_gt (s.c/δ)
  have h := s.hc
  have hp := (show (0:ℝ) < s.c/δ by positivity).trans k
  have hm : 0 < m := by exact_mod_cast hp
  refine ⟨s.c/m,by positivity,?_,path s hm⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact ((div_lt_iff₀ hd).mp k).le

omit s in
theorem unit_product (n : ℕ) : Cascade.product (fun _ => 1) n = 1 := by
  induction n <;> simp_all [Cascade.product]

theorem recursion (he : 0 ≤ ε) (hb : 0 ≤ b) (best : Lower p f d)
    {B : ℝ} (hB : 0 ≤ B) (bd : ∀ i, |f i| ≤ B) :
    (1-R7)*d ≤ (45*b+2808+58*R7)*ε := by
  have h := Cascade.distance (q := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    best hB bd (unit_pos C) (by positivity : 0 ≤ (3*b+285)*ε)
    (by positivity : 0 ≤ (24*b+813)*ε) (flexible s)
  rw [unit_product] at h
  norm_num only [Nat.cast_ofNat] at h
  have a : C.fee 1 ≤ 2*d+116*ε := by
    rw [← s.unit]
    linarith [CornerPrice.mass_bound s.comp,s.best]
  linarith only [h,mul_le_mul_of_nonneg_left a (show 0 ≤ R7 by rw [R7_exact]; norm_num)]

end EMG.Panel
