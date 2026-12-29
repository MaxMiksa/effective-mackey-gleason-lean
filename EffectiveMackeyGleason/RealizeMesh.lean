import EffectiveMackeyGleason.RealizeSpectral
import EffectiveMackeyGleason.MatrixTrials
import EffectiveMackeyGleason.OddFit

noncomputable section
namespace EMG.Realize
open Matrix Finset OddFit Compression
open scoped Matrix.L2OpNorm

variable {n m : ℕ} {x : Space n}

def level (hx : x.IsHermitian) (k : Fin m) : Point n :=
  indicator hx.eigenvectorUnitary (fun i => threshold (hx.eigenvalues i) k)
    (fun i => by simp only [threshold]; split <;> simp)

theorem level_trace (hx : x.IsHermitian) (k : Fin m) :
    matrixMean (level hx k).val =
      Reflected.count Reflected.upper hx.eigenvalues (((k.val:ℝ)+1)/m) := by
  unfold matrixMean
  rw [show (level hx k).val = calcReal hx.eigenvectorUnitary
      (fun i => threshold (hx.eigenvalues i) k) from rfl, calc_trace]
  rfl

theorem level_mesh (hm : 0 < m) (hx : x.IsHermitian)
    (spec : ∀ i, hx.eigenvalues i ∈ Set.Icc (0:ℝ) 1) :
    ‖mean (fun k : Fin m => (level hx k).val) - x‖ ≤ 1/(m:ℝ) := by
  let v : Fin m → Fin n → ℝ := fun k i => threshold (hx.eigenvalues i) k
  have eq : mean (fun k : Fin m => (level hx k).val) - x =
      calcReal hx.eigenvectorUnitary (mean v - hx.eigenvalues) := by
    rw [map_sub, spectral_rep, mean, mean, map_smul, map_sum]
    rfl
  rw [eq]
  apply calc_norm _ _ (by positivity)
  intro i
  simp only [Pi.sub_apply, mean, Pi.smul_apply, Finset.sum_apply, v]
  rw [abs_sub_comm]
  exact threshold_mesh hm (spec i).1 (spec i).2

theorem pair_range (p q : Point n) (hx : x.IsHermitian)
    (e : x+x=p.val+q.val) (i : Fin n) :
    hx.eigenvalues i ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := Reflected.pair_identities p.property.2 q.property.2 e
  obtain ⟨w,pos,_,row,_⟩ := Reflected.weights hx (p.property.1.sub q.property.1) a b
  have k := sum_nonneg (s:=univ) (fun j _ => pos i j)
  rw [row i] at k
  constructor <;> nlinarith [sq_nonneg (hx.eigenvalues i),sq_nonneg (1-hx.eigenvalues i)]

theorem pair_mesh (hm : 0 < m) (p q : Point n) (hx : x.IsHermitian)
    (e : x+x=p.val+q.val) :
    ‖mean (fun k : Fin m => (level hx k).val) - x‖ ≤ 1/(m:ℝ) :=
  level_mesh hm hx (pair_range p q hx e)

theorem even_estimate (hm : 0 < m) (p q : Point n) (hx : x.IsHermitian)
    (e : x+x=p.val+q.val) (f : Point n → ℝ) (φ : Space n →L[ℝ] ℝ)
    {δ z : ℝ} (hz : ‖φ‖ ≤ z)
    (hp : |f p - φ p.val| ≤ δ) (hq : |f q - φ q.val| ≤ δ)
    (hv : ∀ k : Fin m, |f (level hx k) - φ (level hx k).val| ≤ δ) :
    |(f p + f q)/2 - mean (fun k : Fin m => f (level hx k))| ≤ 2*δ + z/m := by
  let y := mean (fun k : Fin m => (level hx k).val)
  have bound : |φ y - φ x| ≤ z/m := by
    rw [← map_sub,← Real.norm_eq_abs,div_eq_mul_one_div]
    exact (φ.le_opNorm _).trans (mul_le_mul hz (pair_mesh hm p q hx e)
      (norm_nonneg _) ((norm_nonneg φ).trans hz))
  have fit : |mean (fun k : Fin m => f (level hx k)) - φ y| ≤ δ := by
    have h := mean_bound hm hv
    simpa only [mean,y,map_smul,map_sum,smul_eq_mul,sum_sub_distrib,mul_sub] using h
  have a := congrArg φ e
  rw [map_add,map_add] at a
  exact abs_le.mpr ⟨by linarith only [a,(abs_le.mp hp).1,(abs_le.mp hq).1,
    (abs_le.mp bound).2,(abs_le.mp fit).2],by linarith only [a,(abs_le.mp hp).2,
    (abs_le.mp hq).2,(abs_le.mp bound).1,(abs_le.mp fit).1]⟩

end EMG.Realize
