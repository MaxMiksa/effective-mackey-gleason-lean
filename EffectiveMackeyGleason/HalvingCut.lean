import EffectiveMackeyGleason.TracialCut

noncomputable section
namespace EMG.TracialCut
open Operator

variable {A : Type*} [CStarAlgebra A] {T : State A} {δ : ℝ}

/-- Scalar dimension data for a finite factor. For a matrix factor the
unit of dimension is the reciprocal of its size; for continuous dimension
the half is exact. Only the half value must be realized. -/
structure Dimension (T : State A) (δ : ℝ) : Prop where
  unit : T.t 1 = 1
  range : 1/3 ≤ δ ∧ δ ≤ 1/2
  half : ∃ e, Projection e ∧ T.t e = δ
  floor : ∀ e, Projection e → T.t e ≤ δ ∨ 1-T.t e ≤ δ
  atom : ∀ e, Projection e → e ≠ 0 → 1-2*δ ≤ T.t e
  compare : ∀ x y, Projection x → Projection y → T.t x ≤ T.t y →
    ∃ z, Projection z ∧ y*z = z ∧ T.t z = T.t x

theorem rev {x y : A} (hx : Projection x) (hy : Projection y) (e : x*y = y) : y*x = y := by
  have q := congrArg star e
  rwa [star_mul,hx.1.star_eq,hy.1.star_eq] at q

theorem diff {x y : A} (hx : Projection x) (hy : Projection y) (e : x*y = y) :
    Projection (x-y) := by
  exact ⟨hx.1.sub hy.1,by rw [sub_mul,mul_sub,mul_sub,hx.2,e,rev hx hy e,hy.2,sub_self,sub_zero]⟩

theorem small_cover (h : Dimension T δ) {d : A} (hd : Projection d)
    (le : T.t d ≤ δ) (nz : d ≠ 0) :
    ∃ b c : A, Projection b ∧ T.t b = δ ∧ Projection c ∧ T.t c = δ ∧ Cover d b c := by
  have D := complement hd
  have H : T.t (1-d) = 1-T.t d := by rw [map_sub,h.unit]
  obtain ⟨e,he,ee⟩ := h.half
  obtain ⟨b,hb,lb,tb⟩ := h.compare e _ he D (by linarith [h.range.2])
  have hw := diff D hb lb
  obtain ⟨a,ha,la,ta⟩ := h.compare _ b hw hb
    (by rw [map_sub,H]; linarith [h.atom d hd nz])
  let t := b-a
  have ht : Projection t := diff hb ha la
  have sub : (1-d)*a = a := by rw [← la,← mul_assoc,lb,la]
  let c := 1-d-a
  have hc : Projection c := diff D ha sub
  have tc : T.t c = δ := by unfold c; rw [map_sub,ta,map_sub T.t (1-d) b]; linarith
  refine ⟨b,c,hb,tb.trans ee,hc,tc,t,ht,?_,?_,?_⟩
  · unfold c t; abel
  · rwa [show 1-b-d = 1-d-b by abel]
  · rw [show 1-c-d = a by unfold c; abel]
    exact ha

theorem balanced_domination (h : Dimension T δ) (d : A) (hd : Projection d) :
    ∃ b c : A, Projection b ∧ T.t b = δ ∧ Projection c ∧ T.t c = δ ∧
      ∀ p, Projection p → score T d p ≤ 2*(energy T b p + energy T c p) := by
  have aux (q : A) (hq : Projection q) (l : T.t q ≤ δ) :
      ∃ b c : A, Projection b ∧ T.t b = δ ∧ Projection c ∧ T.t c = δ ∧
        ∀ p, Projection p → score T q p ≤ 2*(energy T b p + energy T c p) := by
    by_cases z : q = 0
    · obtain ⟨b,hb,tb⟩ := h.half
      refine ⟨b,b,hb,tb,hb,tb,fun p hp => ?_⟩
      rw [projection_score T hp hq,z]
      have e : energy T 0 p = 0 := by simp [energy]
      rw [e]
      linarith [energy_nonneg T hp hb]
    obtain ⟨b,c,hb,tb,hc,tc,k⟩ := small_cover h hq l z
    exact ⟨b,c,hb,tb,hc,tc,fun p hp => cover_bound T hp hq hb hc k⟩
  rcases h.floor d hd with l|l
  · exact aux d hd l
  have le : T.t (1-d) ≤ δ := by rwa [map_sub,h.unit]
  obtain ⟨b,c,hb,tb,hc,tc,q⟩ := aux (1-d) (complement hd) le
  refine ⟨b,c,hb,tb,hc,tc,fun p hp => ?_⟩
  have u := q p hp
  rw [projection_score T hp (complement hd),symmetry] at u
  rwa [projection_score T hp hd]

end EMG.TracialCut
