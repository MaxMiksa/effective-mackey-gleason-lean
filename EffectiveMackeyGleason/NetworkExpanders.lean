import EffectiveMackeyGleason.NetworkCenter

open Finset
noncomputable section
namespace EMG.Network.Expanders
open Center

variable {V E X : Type} [NormedAddCommGroup X]

def endpoint (G : Graph V E) : E ⊕ E → V := Sum.elim G.src G.dst

def oriented (J : E → X) : E ⊕ E → X := Sum.elim J (fun e => -J e)

variable [Fintype E] [DecidableEq V]

def incident (G : Graph V E) (v : V) : Finset (E ⊕ E) :=
  univ.filter (fun a => endpoint G a = v)

def Regular (G : Graph V E) (r : ℕ) : Prop := ∀ v, (incident G v).card = r

variable [Fintype V]


def gap (d : ℝ) : ℝ := 1 - 2 * Real.sqrt (d - 1) / d

/-- Regular graphs can be supplied at any larger order, not necessarily at
every order. The edges are counted once and carry an arbitrary orientation. -/
structure MSS (depth : ℕ) where
  order : ℕ → ℕ
  unbounded : ∀ N, ∃ i, N < order i
  Edges : ℕ → Type
  [finite : ∀ i, Fintype (Edges i)]
  graph : ∀ i, Graph (Fin (order i)) (Edges i)
  regular : ∀ i, Regular (graph i) (2 ^ depth)
  scalar : ∀ i, Gap (graph i) ℝ (2 ^ depth * gap (2 ^ depth))

/-- The two incidences are counted even for a loop. -/
theorem degreeSum (G : Graph V E) {r : ℕ} (h : Regular G r) (f : V → ℝ) :
    (∑ e, f (G.src e)) + (∑ e, f (G.dst e)) = r * ∑ v, f v := by
  have eq : ∑ v, ∑ _a ∈ incident G v, f v = (r : ℝ) * ∑ v, f v := by
    simp only [sum_const, show ∀ v, (incident G v).card = r from h, nsmul_eq_mul, mul_sum]
  rw [← eq]
  simp only [incident, sum_filter]
  rw [sum_comm]
  simp [Fintype.sum_sum_type, endpoint]

/-- The unnormalised graph Laplacian quadratic form. -/
theorem graphEnergy (G : Graph V E) {r : ℕ} (h : Regular G r) (z : V → ℝ) :
    ∑ e, ‖z (G.src e) - z (G.dst e)‖ ^ 2 =
      r * (∑ v, ‖z v‖ ^ 2) - 2 * ∑ e, z (G.src e) * z (G.dst e) := by
  rw [← degreeSum G h (fun v => ‖z v‖ ^ 2), ← sum_add_distrib, mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Only an upper bound on the adjacency form on constants' orthogonal
complement is needed. A bipartite negative eigenvalue is harmless. -/
def AdjacencyUpper (G : Graph V E) (r : ℝ) : Prop :=
  ∀ z : V → ℝ, ∑ v, z v = 0 →
    2 * ∑ e, z (G.src e) * z (G.dst e) ≤
      2 * Real.sqrt (r - 1) * ∑ v, ‖z v‖ ^ 2

theorem scalarGap (G : Graph V E) {r : ℕ} (hr : 0 < r) (h : Regular G r)
    (spec : AdjacencyUpper G r) : Gap G ℝ (r * gap r) := by
  intro z hz
  have hp : (r : ℝ) ≠ 0 := by positivity
  rw [graphEnergy G h, gap, mul_sub, mul_one, mul_div_cancel₀ _ hp, sub_mul]
  exact sub_le_sub_left (spec z hz) _

/-- Constructor using a one-sided Ramanujan adjacency estimate. -/
def MSS.ofAdjacency {depth : ℕ} (order : ℕ → ℕ)
    (unbounded : ∀ N, ∃ i, N < order i) (Edges : ℕ → Type)
    [∀ i, Fintype (Edges i)] (graph : ∀ i, Graph (Fin (order i)) (Edges i))
    (regular : ∀ i, Regular (graph i) (2 ^ depth))
    (spec : ∀ i, AdjacencyUpper (graph i) (2 ^ depth)) : MSS depth where
  order := order
  unbounded := unbounded
  Edges := Edges
  graph := graph
  regular := regular
  scalar := by
    intro i
    have hs : AdjacencyUpper (graph i) ((2 ^ depth : ℕ) : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using spec i
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      scalarGap (graph i) (by positivity : 0 < (2 : ℕ) ^ depth) (regular i) hs

end EMG.Network.Expanders
