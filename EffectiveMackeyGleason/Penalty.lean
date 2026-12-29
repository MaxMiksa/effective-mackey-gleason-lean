import EffectiveMackeyGleason.Fields

noncomputable section
namespace EMG.Penalty
open Filter Topology

def c : ℝ := 2.02
def base : ℝ := (2*41+2)*(1+1/(c/2-1))
def terminal (D E : ℝ) := 3*D+3*E+2*base

theorem base_value : base = 8484 := by norm_num [base,c]

variable {P : Type*} {μ τ : P → ℝ} {d ε ξ : ℝ}

def score (μ τ : P → ℝ) (x : P × P) :=
  μ x.1 - μ x.2 - c*(τ x.1+τ x.2)

def TopPair (μ τ : P → ℝ) (pairs : Set (P × P)) (x : P × P) (ξ : ℝ) :=
  ∀ y ∈ pairs, score μ τ y ≤ score μ τ x + ξ

theorem select (pairs : Set (P × P)) (hne : pairs.Nonempty) (hξ : 0 < ξ)
    (b : ∀ p, |μ p| ≤ d) (pos : ∀ p, 0 ≤ τ p) :
    ∃ x ∈ pairs, TopPair μ τ pairs x ξ := by
  let S := score μ τ '' pairs
  have h : BddAbove S := by
    refine ⟨2*d,?_⟩
    rintro _ ⟨⟨a,b'⟩,_,rfl⟩
    simp only [score,c]
    linarith [(abs_le.mp (b a)).2,(abs_le.mp (b b')).1,pos a,pos b']
  obtain ⟨_,⟨x,hx,rfl⟩,k⟩ := exists_lt_of_lt_csSup (hne.image (score μ τ))
    (show sSup S - ξ < sSup S by linarith)
  refine ⟨x,hx,fun y hy => ?_⟩
  have t := le_csSup h (show score μ τ y ∈ S from ⟨y,hy,rfl⟩)
  change sSup S - ξ < score μ τ x at k
  linarith

theorem insert {pairs : Set (P × P)} {a b p u v : P}
    (h : TopPair μ τ pairs (a,b) ξ)
    (l : (u,b) ∈ pairs) (r : (a,v) ∈ pairs)
    (hl : |μ u-μ a-μ p| ≤ ε) (hr : |μ v-μ b-μ p| ≤ ε)
    (tl : τ u = τ a + τ p) (tr : τ v = τ b + τ p) :
    |μ p| ≤ c*τ p + ε+ξ := by
  have i := h _ l
  have j := h _ r
  simp only [score,tl,tr] at i j
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hr).2], by linarith [(abs_le.mp hl).1]⟩

theorem variation {u v w a b : ℝ}
    (top : |u-a| ≤ ε) (bottom : |v-b| ≤ ε)
    (diff : w = u-v) : |w-(a-b)| ≤ 2*ε := by
  exact abs_le.mpr ⟨by linarith [(abs_le.mp top).1,(abs_le.mp bottom).2],
    by linarith [(abs_le.mp top).2,(abs_le.mp bottom).1]⟩

theorem positive_part {V charge mass : ℝ} (err : |V-charge| ≤ 41*(2*ε))
    (lower : charge ≤ mass) : V ≤ mass+82*ε := by linarith [(abs_le.mp err).2]

theorem total_mass {V charge mass : ℝ} (err : |V-charge| ≤ 41*(2*ε))
    (v : V ≤ 2*d) (neg : mass-charge ≤ 41*(2*ε)) : mass ≤ 2*d+164*ε := by
  linarith [(abs_le.mp err).1]

theorem deletion {pairs : Set (P × P)} {a b u v x y : P} {m V : ℝ}
    (h : TopPair μ τ pairs (a,b) ξ) (sub : (u,v) ∈ pairs)
    (l : |μ a-μ u-μ x| ≤ ε) (r : |μ b-μ v-μ y| ≤ ε)
    (half : m/2 ≤ τ a+τ b-(τ u+τ v))
    (osc : μ x - μ y ≤ V) (ctrl : V ≤ m+82*ε) :
    m ≤ (84*ε+ξ)/(c/2-1) := by
  have k := h _ sub
  simp only [score,c] at k
  unfold c
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2.02/2-1)]
  linarith [(abs_le.mp l).2,(abs_le.mp r).1]

theorem complement {m t x y z : ℝ} (heavy : m ≤ (84*ε+ξ)/(c/2-1))
    (outside : |x| ≤ c*t+ε+ξ) (inside : |y| ≤ m+82*ε) (merge : |z-x-y| ≤ ε) :
    |z| ≤ c*t + base*ε + 101*ξ := by
  rw [base_value]
  unfold c at *
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2.02/2-1)] at heavy
  exact abs_le.mpr ⟨by linarith [(abs_le.mp outside).1,(abs_le.mp inside).1,(abs_le.mp merge).1],
    by linarith [(abs_le.mp outside).2,(abs_le.mp inside).2,(abs_le.mp merge).2]⟩

theorem reflected {u v w a b F G H D E t t₁ t₂ : ℝ}
    (even : |(u+v)/2-F-G| ≤ 3*D*ε)
    (odd : |(u-v)/2-a| ≤ E*ε)
    (swap : |F-H-2*b| ≤ 2*E*ε)
    (left : |H| ≤ c*t₁+base*ε+101*ξ)
    (right : |G| ≤ c*t₂+base*ε+101*ξ)
    (mass : t₁+t₂=t) (adj : w=u-a-2*b) :
    |w| ≤ c*t+terminal D E*ε+202*ξ := by
  rw [← mass]
  unfold terminal
  exact abs_le.mpr ⟨by linarith [(abs_le.mp even).1,(abs_le.mp odd).1,(abs_le.mp swap).1,
    (abs_le.mp left).1,(abs_le.mp right).1],by linarith [(abs_le.mp even).2,
    (abs_le.mp odd).2,(abs_le.mp swap).2,(abs_le.mp left).2,(abs_le.mp right).2]⟩

theorem central {g b i x y ν t u A : ℝ}
    (l : |g-i-x| ≤ ε) (r : |b-i-y| ≤ ε) (ctr : |b-ν| ≤ 41*ε)
    (hx : |x| ≤ c*t+A*ε+202*ξ) (hy : |y| ≤ c*u+A*ε+202*ξ) :
    |g-ν| ≤ c*(t+u)+(2*A+41+2)*ε+404*ξ := by
  exact abs_le.mpr ⟨by linarith [(abs_le.mp l).1,(abs_le.mp r).2,(abs_le.mp ctr).1,
    (abs_le.mp hx).1,(abs_le.mp hy).2], by linarith [(abs_le.mp l).2,(abs_le.mp r).1,
    (abs_le.mp ctr).2,(abs_le.mp hx).2,(abs_le.mp hy).1]⟩

theorem average {g a m b : ℝ} {v t u : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 m))
    (hu : Tendsto u atTop (𝓝 1))
    (h : ∀ n, |u n*g-v n| ≤ c*t n+u n*b) :
    |g-a| ≤ c*m+b := by
  simpa using le_of_tendsto_of_tendsto
    (((hu.mul_const g).sub hv).abs)
    ((ht.const_mul c).add (hu.mul_const b)) (Filter.Eventually.of_forall h)

theorem potential {x y : ℝ} (h : 0 ≤ x) (u : x ≤ 1) (e : y^3 = (4*x*(1-x))^2) :
    2*x*(1-x) ≤ y/2 ∧ y/2 ≤ 1/2 := by
  have p : 0 ≤ 4*x*(1-x) := by nlinarith
  have q : 4*x*(1-x) ≤ 1 := by nlinarith [sq_nonneg (2*x-1)]
  have k : (4*x*(1-x))^3 ≤ y^3 := by
    rw [e,pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) q
  have z : y^3 ≤ (1:ℝ)^3 := by rw [e]; nlinarith
  have a := (show Odd 3 by decide).strictMono_pow.le_iff_le.mp k
  have b := (show Odd 3 by decide).strictMono_pow.le_iff_le.mp z
  constructor <;> linarith

end EMG.Penalty
