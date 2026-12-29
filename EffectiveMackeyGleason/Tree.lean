import EffectiveMackeyGleason.Assembly
import EffectiveMackeyGleason.Accounts
import EffectiveMackeyGleason.Scales

noncomputable section
namespace EMG
open Finset
namespace Ledger
open Compression

/-- Data at one center character, before estimating the compressed entropy.
The same cross energies d occur in the moment tests and the balanced cut. -/
structure Node where
  table : Finset ℕ
  w : ℕ → ℝ
  r : ℕ → ℝ
  d : ℕ → ℝ
  V : ℕ → ℝ
  M : ℕ → ℝ
  D : ℕ → ℝ
  nonneg : ∀ i ∈ table, 0 ≤ w i
  weight : ∑ i ∈ table, w i ≤ 8
  prob : ∀ i ∈ table, 0 ≤ r i ∧ r i ≤ 1
  law : ∀ i ∈ table, MomentLaw (r i) (d i) (V i) (M i)
  mesh : ∀ i ∈ table, D i ≤ M i + 1/Compression.grid
  averaging : 64*rho ≤ ∑ i ∈ table, w i*h (r i) →
    ∃ U P : ℝ, 2*((∑ i ∈ table, w i/(h (r i)+rho)*(r i*(1-r i)))-8*rho) ≤ U ∧
      U ≤ 16*P+rho ∧ P ≤ 4*(∑ i ∈ table, w i/(h (r i)+rho)*d i)

def before (q : Node) := ∑ i ∈ q.table, q.w i*h (q.r i)
def after (q : Node) := ∑ i ∈ q.table, q.w i*q.D i

theorem node_decay (q : Node) :
    after q ≤ (1-gamma)*before q + 64*rho + 8/Compression.grid := by
  apply compression q.nonneg q.weight q.prob q.law q.mesh
  intro big
  obtain ⟨_,_,avg,mesh,bal⟩ := q.averaging big
  exact common_cut big (regularization q.nonneg q.weight q.prob) avg mesh bal

/-- A scalar layer after evaluating the already chosen central bin. -/
structure Layer (z u m b : ℝ) where
  nodes : Finset ℕ
  a : ℕ → ℝ
  data : ℕ → Node
  nonneg : ∀ i ∈ nodes, 0 ≤ a i
  T : ℕ → ℝ
  fees : ℕ → ℝ
  mass : ∑ i ∈ nodes, a i ≤ 1
  count : (nodes.card : ℝ) ≤ m
  support : ∀ i ∈ nodes, Accounts.Packing (T i) (a i) z u m
  charges : ∀ i ∈ nodes, Accounts.Internal (fees i) (T i) b u

/-- Stopped branches may be charged at the stopping layer and omitted
from the terminal list. -/
structure Tree (δ z u m b : ℝ) where
  positive : 0 ≤ z
  value : ℕ → ℝ
  root : ∃ A B, value 0+δ = A+B ∧ |A| ≤ 64*u ∧ |B| ≤ 3*(8/Compression.grid)*z
  layer : ℕ → Layer z u m b
  step : ∀ k < Compression.depth,
    |value k - value (k+1)| ≤ ∑ i ∈ (layer k).nodes, (layer k).fees i
  entropy : ℕ → ℝ
  initial : ∃ q : Node, entropy 0 ≤ before q
  active : ∀ k < Compression.depth,
    entropy k = ∑ i ∈ (layer k).nodes, (layer k).a i * before ((layer k).data i)
  children : ∀ k < Compression.depth,
    entropy (k+1) ≤ ∑ i ∈ (layer k).nodes, (layer k).a i * after ((layer k).data i)
  leaves : Finset ℕ
  alpha : ℕ → ℝ
  dispersion : ℕ → ℝ
  coeff : ℕ → ℝ
  terminal : ℕ → ℝ
  mass : ∑ i ∈ leaves, alpha i ≤ 1
  count : (leaves.card : ℝ) ≤ m
  branches : leaves.card ≤ 2^EMG.depth
  endMass : ∑ i ∈ leaves, alpha i * dispersion i ≤ entropy Compression.depth
  merges : ∀ i ∈ leaves, ∃ q : Accounts.Merge (terminal i) (alpha i) (dispersion i) z u m b,
    coeff i = Accounts.coefficient q
  total : value Compression.depth = ∑ i ∈ leaves, terminal i

theorem evaluate {δ z u m b : ℝ} (hu : 0 ≤ u) (hm : 1 ≤ m) (hb : b ≤ m)
    (hn : (Compression.depth : ℝ) ≤ m) (bn : 0 ≤ b) (blog : b ≤ 2^49)
    (ratio : (2:ℝ)^EMG.depth / m ≤ 1/2^256) (w : Tree δ z u m b) : |δ| ≤ z / 2^20 + 2^40*m^4*u := by
  obtain ⟨q,initial⟩ := w.initial
  have start := initial.trans (root_entropy q.nonneg q.weight q.prob)
  have loss := w.endMass.trans (weighted_tree
    (nodes:=fun k => (w.layer k).nodes) (a:=fun k => (w.layer k).a)
    (H:=fun k i => before ((w.layer k).data i)) (C:=fun k i => after ((w.layer k).data i))
    start w.active w.children (fun k _ => (w.layer k).nonneg)
    (fun k _ => (w.layer k).mass) (fun _ _ _ _ => node_decay _)).le
  have pos := zero_lt_one.trans_le hm
  have sparse : (w.leaves.card : ℝ) / m ≤ 1/2^256 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast w.branches :
      (w.leaves.card : ℝ) ≤ (2:ℝ)^EMG.depth) pos.le).trans ratio
  have small := (all_leaves (cost:=w.coeff) bn blog sparse w.mass loss (by
    intro i hi
    obtain ⟨q,hq⟩ := w.merges i hi
    rw [hq]
    exact Accounts.level_bound pos q)).le
  have last := terminal_total (value:=w.terminal) hu w.positive hm w.count small (by
    intro i hi
    obtain ⟨q,hq⟩ := w.merges i hi
    rw [hq]
    exact Accounts.merge_charge hu w.positive q)
  rw [← w.total] at last
  obtain ⟨A,B,eq,hA,hB⟩ := w.root
  have startFee := root_charge hA hB
  rw [← eq] at startFee
  have H := per_piece hu w.positive hm hb hn blog startFee (fun k hk => (w.step k hk).trans
    (internal_layer (T:=(w.layer k).T) pos w.positive hu bn
      (w.layer k).mass (w.layer k).count
      (fun i hi => Accounts.support w.positive hu ((w.layer k).support i hi))
      (fun i hi => Accounts.internal_bound hu bn ((w.layer k).charges i hi)))) last
  simpa only [div_eq_mul_inv, one_mul, mul_comm z] using H

theorem evaluate_fixed {δ z u : ℝ} (hu : 0 ≤ u) (w : Tree δ z u width bits) :
    |δ| ≤ z / 2^20 + 2^40*(width:ℝ)^4*u := by
  have hb : bits ≤ width := (Nat.lt_two_pow_self (n:=bits)).le
  have hn : EMG.depth ≤ bits := by have := width_large; omega
  exact evaluate hu width_real (by exact_mod_cast hb) (by
    change (EMG.depth : ℝ) ≤ _
    exact_mod_cast hn.trans hb) (Nat.cast_nonneg _) (by exact_mod_cast bits_lt.le) leaf_ratio w

variable {X : Type*} [NormedAddCommGroup X]

structure Central (F : X → ℝ) (T u : ℝ) (x y : X) where
  n : ℕ
  count : n ≤ 2^EMG.depth * 2^(width^2) * (width+1)^(width+width^2)
  values : Fin n → ℝ
  costs : Fin n → ℝ
  directSum : ∑ i, costs i ≤ T + 8*((slices : ℝ)+1)*u
  glue : |defect F x y - ∑ i, values i| ≤ 8*((slices : ℝ)+1)*u
  records : ∀ i, Tree (values i) (costs i) u width bits

def FiniteInput (F : X → ℝ) (u : ℝ) : Prop :=
  ∀ T, IsLeast {t | OnBall F t} T →
    ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Nonempty (Central F T u x y)

theorem finite_tree {F : X → ℝ} {u B : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ B)
    (g : Growth F B) (w : FiniteInput F u) : FiniteTree F u width slices := by
  let s := {t | OnBall F t}
  have ne : s.Nonempty := ⟨8*B, ball_cost hb g⟩
  have t : IsLeast s (sInf s) := by
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      exact le_csInf ne (fun _ h => h x y hx hy)
    · have lb : BddBelow s := ⟨0, fun _ h => (abs_nonneg _).trans
        (h 0 0 (by simp) (by simp))⟩
      exact fun _ h => csInf_le lb h
  refine ⟨_,t,?_⟩
  intro x y hx hy
  obtain ⟨r⟩ := w _ t x y hx hy
  exact ⟨⟨r.n,by exact_mod_cast r.count.trans slices_count,r.values,r.costs,
    r.directSum,r.glue,fun i => evaluate_fixed hu (r.records i)⟩⟩

end Ledger
end EMG
