import EffectiveMackeyGleason.Matching
import EffectiveMackeyGleason.MatrixTrace

noncomputable section
namespace EffectiveMackeyGleason.Matching
open Matrix Finset Equiv EMG.Compression
open scoped Matrix
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def cell (i j : Fin n) : Mat n := fun a b => if a = i then if b = j then 1 else 0 else 0

theorem cell_mul (x : Mat n) (i j a b : Fin n) :
    (x * cell i j) a b = if b = j then x a i else 0 := by
  simp [Matrix.mul_apply,cell,mul_ite]

theorem cell_trace (x : Mat n) (i j k l : Fin n) :
    (x * cell i j * x * cell k l).trace = x l i * x j k := by
  simp [Matrix.trace,diag_apply,cell_mul,Matrix.mul_apply,cell,mul_ite,ite_mul]

def flipBlock (σ : Perm (Fin n)) (i : Fin n) := cell (mate σ i) i

def symmetry (σ : Perm (Fin n)) (s : Fin n → Bool) := signedSum σ (flipBlock σ) s

theorem symmetry_sq (σ : Perm (Fin n)) (s : Fin n → Bool) :
    symmetry σ s * symmetry σ s = 1 := by
  apply signed_involution
  · intro i j h
    have a : i ≠ mate σ j := fun k => h (by rw [k,mate_twice])
    ext u v
    rw [flipBlock,flipBlock,cell_mul]
    simp [cell,a.symm]
  · ext u v
    let e : Perm (Fin n) := ⟨mate σ,mate σ,mate_twice σ,mate_twice σ⟩
    rw [Matrix.sum_apply,← Equiv.sum_comp e]
    change (∑ i, (flipBlock σ (mate σ i) * flipBlock σ (mate σ (mate σ i))) u v) = _
    simp [flipBlock,cell_mul,mate_twice,cell,Matrix.one_apply,ite_and,eq_comm]

theorem symmetry_star (σ : Perm (Fin n)) (s : Fin n → Bool) :
    (symmetry σ s).IsHermitian := by
  let e : Perm (Fin n) := ⟨mate σ,mate σ,mate_twice σ,mate_twice σ⟩
  let F := fun i => if s (tag σ i) then flipBlock σ i else -flipBlock σ i
  change (∑ i, F i)ᴴ = ∑ i, F i
  rw [conjTranspose_sum,← Equiv.sum_comp e F]
  apply sum_congr rfl
  intro i _
  have h : (flipBlock σ i)ᴴ = flipBlock σ (mate σ i) := by
    ext u v
    simp [flipBlock,conjTranspose_apply,cell,mate_twice]
    split_ifs <;> simp_all
  change (F i)ᴴ = F (mate σ i)
  simp [F,tag_mate,apply_ite Matrix.conjTranspose,h]

def tr (n : ℕ) : Mat n →+ ℝ where
  toFun x := x.trace.re
  map_zero' := by simp
  map_add' _ _ := by simp

theorem matching_trace_degree {k : ℕ} (hk : 0 < k) (hn : k+1 ≤ n) (y : Mat n) (hy : y.IsHermitian) (hz : y.trace.re = 0) :
    ∑ σ : Perm (Fin n), weight (Perm (Fin n)) *
      (∑ s : Fin n → Bool, weight (Fin n → Bool) *
        (y * symmetry σ s * y * symmetry σ s).trace.re) ≤ (y*y).trace.re / (k:ℝ) := by
  let C := fun (σ : Perm (Fin n)) (i j : Fin n) =>
    tr n (y * flipBlock σ i * y * flipBlock σ j)
  have self (σ : Perm (Fin n)) (i : Fin n) : C σ i i ≤ ‖y i (mate σ i)‖^2 := by
    change (y * cell _ _ * y * cell _ _).trace.re ≤ _
    rw [cell_trace]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,pow_two])
  have zero (i : Fin n) : (y i i).im = 0 := by
    have k := congrArg Complex.im (hy.apply i i)
    rw [Complex.star_def,Complex.conj_im] at k
    linarith
  have t := signed_matching_degree hk hn (fun i => (y i i).re)
    (by simpa [Matrix.trace,Complex.re_sum] using hz)
    (fun i j => ‖y i j‖^2) (fun _ _ => sq_nonneg _)
    C (fun _ _ => 0) 0 (by simp)
    (fun σ i h => by simpa [← h] using self σ i) (fun σ i _ => self σ i)
    (by
      intro σ i _
      change (y * cell _ _ * y * cell _ _).trace.re ≤ _
      simp [cell_trace,mate_twice,Complex.mul_re,zero,mul_comm])
  have a : (y*y).trace.re = ∑ i, ∑ j, ‖y i j‖^2 := by
    simp [Matrix.trace,Complex.re_sum,hermitian_square_diag hy]
  simp only [add_zero] at t
  rw [a]
  apply le_trans _ t
  apply le_of_eq
  refine sum_congr rfl (fun σ _ => congrArg (weight (Perm (Fin n)) * ·) ?_)
  refine sum_congr rfl (fun s _ => congrArg (weight (Fin n → Bool) * ·) ?_)
  exact trace_quadratic (tr n) y σ (flipBlock σ) s

theorem matching_trace (hn : 63 ≤ n) (y : Mat n) (hy : y.IsHermitian) (hz : y.trace.re = 0) :
    ∑ σ : Perm (Fin n), weight (Perm (Fin n)) *
      (∑ s : Fin n → Bool, weight (Fin n → Bool) *
        (y * symmetry σ s * y * symmetry σ s).trace.re) ≤ (y*y).trace.re / 62 := by
  simpa using matching_trace_degree (k:=62) (by decide) hn y hy hz


def centered (p : Mat n) : Mat n := p - matrixMean p • (1 : Mat n)

theorem projection_average_degree {k : ℕ} (hk : 0 < k) (hn : k+1 ≤ n) (p : Mat n) (hp : p.IsHermitian) (e : p*p=p) :
    ∑ σ : Perm (Fin n), weight (Perm (Fin n)) *
      (∑ s : Fin n → Bool, weight (Fin n → Bool) *
        matrixMean (centered p * symmetry σ s * centered p * symmetry σ s)) ≤
      matrixMean p * (1 - matrixMean p) / (k:ℝ) := by
  let r := matrixMean p
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have trp : p.trace.re = r * n := by
    simp [r,matrixMean,pos.ne']
  have h : (centered p).IsHermitian := hp.sub (by simp [Matrix.IsHermitian])
  have z : (centered p).trace.re = 0 := by
    change (p - r • (1 : Mat n)).trace.re = 0
    simp [trace_smul,trp]
  have t := matching_trace_degree hk hn (centered p) h z
  have a : (centered p * centered p).trace.re = r*(1-r)*n := by
    change ((p-r • (1 : Mat n))*(p-r • (1 : Mat n))).trace.re = _
    simp [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,e,trace_smul,trp]
    ring
  rw [a] at t
  change _ ≤ r*(1-r)/(k:ℝ)
  simp only [matrixMean,Fintype.card_fin,← mul_div_assoc,← Finset.sum_div]
  apply (div_le_iff₀ pos).mpr
  exact t.trans_eq (by ring)

theorem projection_average (hn : 63 ≤ n) (p : Mat n) (hp : p.IsHermitian) (e : p*p=p) :
    ∑ σ : Perm (Fin n), weight (Perm (Fin n)) *
      (∑ s : Fin n → Bool, weight (Fin n → Bool) *
        matrixMean (centered p * symmetry σ s * centered p * symmetry σ s)) ≤
      matrixMean p * (1 - matrixMean p) / 62 := by
  simpa using projection_average_degree (k:=62) (by decide) hn p hp e

end EffectiveMackeyGleason.Matching
