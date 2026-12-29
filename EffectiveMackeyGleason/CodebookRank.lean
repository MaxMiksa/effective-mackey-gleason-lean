import EffectiveMackeyGleason.CodebookPairs

noncomputable section
namespace EMG.Codebook
open Finset Equiv Matrix
open EffectiveMackeyGleason.Matching (Mat cell cell_mul cell_trace tr sign sign_average weight)
variable {n : ℕ}

theorem trace_reflection (hn : 124 ≤ n) (σ : Perm (Fin n)) (s : Signs n) :
    (reflection σ s).trace.re = if s none then (fixed n:ℝ) else -(fixed n:ℝ) := by
  have h (i : Fin n) : (block σ i).trace = if partner i = i then 1 else 0 := by
    simp [block,Matrix.trace,cell,eq_comm]
  have u (i : Fin n) :
      (if s (label i) then block σ i else -block σ i).trace.re =
        if partner i = i then (if s none then 1 else -1) else 0 := by
    by_cases e : partner i = i <;> simp [apply_ite Matrix.trace,h,e,label]
    split <;> simp
  rw [reflection,Matrix.trace_sum,Complex.re_sum]
  simp_rw [u]
  rw [← sum_filter,sum_const,fixed_count hn,nsmul_eq_mul]
  split <;> simp

def lower (n : ℕ) : Prop := (n - fixed n)/2 % 3 = 0

instance (n : ℕ) : Decidable (lower n) := by unfold lower; infer_instance

def oriented (σ : Perm (Fin n)) (s : Signs n) : Mat n :=
  if lower n ↔ s none = true then reflection σ s else -reflection σ s

theorem oriented_trace (hn : 124 ≤ n) (σ : Perm (Fin n)) (s : Signs n) :
    (oriented σ s).trace.re = if lower n then (fixed n:ℝ) else -(fixed n:ℝ) := by
  unfold oriented
  by_cases h : lower n <;> cases e : s none <;> simp [h,trace_reflection hn,e]

theorem oriented_sq (σ : Perm (Fin n)) (s : Signs n) :
    oriented σ s * oriented σ s = 1 := by
  unfold oriented
  split <;> simp [reflection_sq]

theorem oriented_star (σ : Perm (Fin n)) (s : Signs n) :
    (oriented σ s).IsHermitian := by
  unfold oriented
  split
  · exact reflection_star σ s
  · exact (reflection_star σ s).neg

def negative (σ : Perm (Fin n)) (s : Signs n) : Mat n :=
  (1/2 : ℝ) • (1 - oriented σ s)

theorem negative_star (σ : Perm (Fin n)) (s : Signs n) :
    (negative σ s).IsHermitian := by
  simp [IsHermitian,negative,(oriented_star σ s).eq]

theorem negative_sq (σ : Perm (Fin n)) (s : Signs n) :
    negative σ s * negative σ s = negative σ s := by
  unfold negative
  rw [smul_mul_assoc,mul_smul_comm,sub_mul,one_mul,mul_sub,mul_one,oriented_sq]
  module

theorem negative_rank (hn : 124 ≤ n) (σ : Perm (Fin n)) (s : Signs n) :
    (negative σ s).rank % 3 = 0 ∧ (negative σ s).rank ≤ 3*(n/5) := by
  have t : 2 * ((negative σ s).rank:ℝ) =
      (n:ℝ) - (if lower n then (fixed n:ℝ) else -(fixed n:ℝ)) := by
    rw [← EMG.Compression.projection_trace_rank (negative_star σ s) (negative_sq σ s)]
    simp [negative,trace_smul,oriented_trace hn]
  obtain ⟨a,b,c,_⟩ := ranks hn
  by_cases h : lower n
  · rw [if_pos h] at t
    have u : 2 * (negative σ s).rank + fixed n = n := by
      exact_mod_cast (show 2 * ((negative σ s).rank:ℝ) + fixed n = (n:ℝ) by linarith)
    unfold lower at h
    omega
  · rw [if_neg h,sub_neg_eq_add] at t
    have u : 2 * (negative σ s).rank = n + fixed n := by exact_mod_cast t
    unfold lower at h
    omega

end EMG.Codebook
