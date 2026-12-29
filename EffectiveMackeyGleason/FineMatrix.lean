import EffectiveMackeyGleason.FineLink
import EffectiveMackeyGleason.MatrixTrials

/-!
A common signed matching for a finite table of matrix projections.
The spectral profiles are actual normalized eigenvalue counts of the
pinched matrices. No spectral law or moment bound is assumed.
-/

noncomputable section
namespace EffectiveMackeyGleason.FineMatrix

open Finset Equiv Matrix Matching
open EMG.Compression (matrixMean matrixMean_range)
open EffectiveMackeyGleason.Mirror (h sample potential Tails moment)
open EMG.Reflected (count strict trace_law)
open scoped Matrix

variable {n : ℕ}

abbrev Trial (n : ℕ) := Perm (Fin n) × (Fin n → Bool)

def mass (_ : Trial n) : ℝ := weight (Perm (Fin n)) * weight (Fin n → Bool)

theorem mass_pos (a : Trial n) : 0 < mass a :=
  mul_pos (weight_pos _) (weight_pos _)

theorem mass_sum (n : ℕ) : ∑ a : Trial n, mass a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mass, ← mul_sum, total_weight, mul_one]

def pinch (p : Mat n) (a : Trial n) : Mat n :=
  (1/2 : ℝ) • (p + symmetry a.1 a.2 * p * symmetry a.1 a.2)

theorem pinch_add (p : Mat n) (a : Trial n) :
    pinch p a + pinch p a = p + symmetry a.1 a.2 * p * symmetry a.1 a.2 := by
  rw [pinch, ← add_smul, add_halves, one_smul]

theorem pinch_star {p : Mat n} (hp : p.IsHermitian) (a : Trial n) :
    (pinch p a).IsHermitian := by
  have hs := symmetry_star a.1 a.2
  simp [IsHermitian,pinch,hp.eq,hs.eq,Matrix.mul_assoc]

def closedTail {p : Mat n} (hp : p.IsHermitian) (a : Trial n) :=
  count EMG.Reflected.upper (pinch_star hp a).eigenvalues

def openTail {p : Mat n} (hp : p.IsHermitian) (a : Trial n) :=
  count strict (pinch_star hp a).eigenvalues

def quadratic (p : Mat n) (a : Trial n) :=
  matrixMean (centered p * symmetry a.1 a.2 * centered p * symmetry a.1 a.2)

theorem average (hn : 129 ≤ n) {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) :
    ∑ a : Trial n, mass a * quadratic p a ≤ matrixMean p * (1-matrixMean p)/128 := by
  rw [Fintype.sum_prod_type]
  simpa only [mass,quadratic,← mul_sum,mul_assoc,Nat.cast_ofNat] using
    projection_average_degree (k:=128) (by decide) hn p hp e

theorem law [NeZero n] {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) (a : Trial n) :
    Tails (matrixMean p) (closedTail hp a) (openTail hp a) ∧
    moment (matrixMean p) (closedTail hp a) =
      (matrixMean p*(1-matrixMean p) - quadratic p a)/2 :=
  trace_law e hp (symmetry_sq a.1 a.2) (symmetry_star a.1 a.2)
    (pinch_add p a) (pinch_star hp a)

theorem expected_sample (hn : 129 ≤ n) {m : ℕ} (hm : 0 < m)
    {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) :
    ∑ a : Trial n, mass a * sample m (closedTail hp a) ≤
      870015/1000000*h (matrixMean p) + 1/(2*(m:ℝ)) := by
  letI : NeZero n := ⟨by omega⟩
  exact FineMirror.sampled_contraction_exact (matrixMean_range hp e) hm mass (quadratic p)
    (fun a => (mass_pos a).le) (mass_sum n) (closedTail hp) (openTail hp)
    (fun a => (law hp e a).1) (fun a => (law hp e a).2) (average hn hp e)

theorem expected_potential (hn : 129 ≤ n) {p : Mat n} (hp : p.IsHermitian) (e : p*p=p) :
    ∑ a : Trial n, mass a * potential (closedTail hp a) ≤
      870015/1000000*h (matrixMean p) := by
  letI : NeZero n := ⟨by omega⟩
  exact FineMirror.spectral_contraction_exact (matrixMean_range hp e) mass (quadratic p)
    (fun a => (mass_pos a).le) (mass_sum n) (closedTail hp) (openTail hp)
    (fun a => (law hp e a).1) (fun a => (law hp e a).2) (average hn hp e)

theorem select_trial {κ : Type*} [Fintype κ] (c b : κ → ℝ) (f : κ → Trial n → ℝ)
    (hb : ∀ j, ∑ a, mass a * f j a ≤ b j) :
    ∃ a, ∑ j, |c j| * f j a ≤ ∑ j, |c j| * b j := by
  by_contra! h
  have ht : ∑ a : Trial n, mass a * (∑ j, |c j| * b j) <
      ∑ a : Trial n, mass a * (∑ j, |c j| * f j a) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun a _ => mul_lt_mul_of_pos_left (h a) (mass_pos a))
  rw [← sum_mul,mass_sum,one_mul] at ht
  simp only [mul_sum] at ht
  rw [sum_comm] at ht
  refine (not_le_of_gt ht) (sum_le_sum ?_)
  intro j _
  simp_rw [mul_left_comm (mass _) |c j|, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)

/-- One signed matching works for the entire table. -/
theorem common_sample (hn : 129 ≤ n) {m : ℕ} (hm : 0 < m)
    {κ : Type*} [Fintype κ] (c : κ → ℝ) (hc : ∑ j, |c j| ≤ 1)
    (p : κ → Mat n) (hp : ∀ j, (p j).IsHermitian) (e : ∀ j, p j*p j=p j) :
    ∃ a : Trial n, ∑ j, |c j| * sample m (closedTail (hp j) a) ≤
      870015/1000000 * (∑ j, |c j| * h (matrixMean (p j))) + 1/(2*(m:ℝ)) := by
  obtain ⟨a,ha⟩ := select_trial c _ (fun j a => sample m (closedTail (hp j) a))
    (fun j => expected_sample hn hm (hp j) (e j))
  refine ⟨a,ha.trans ?_⟩
  simp only [mul_add,sum_add_distrib,← sum_mul]
  apply add_le_add
  · rw [mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)
  · simpa using mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 1/(2*(m:ℝ)))

theorem common_potential (hn : 129 ≤ n)
    {κ : Type*} [Fintype κ] (c : κ → ℝ)
    (p : κ → Mat n) (hp : ∀ j, (p j).IsHermitian) (e : ∀ j, p j*p j=p j) :
    ∃ a : Trial n, ∑ j, |c j| * potential (closedTail (hp j) a) ≤
      870015/1000000 * (∑ j, |c j| * h (matrixMean (p j))) := by
  obtain ⟨a,ha⟩ := select_trial c _ (fun j a => potential (closedTail (hp j) a))
    (fun j => expected_potential hn (hp j) (e j))
  refine ⟨a,ha.trans ?_⟩
  rw [mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

/-- The negative spectral projection of the signed matching. -/
def cut (a : Trial n) : Mat n := (1/2 : ℝ) • (1 - symmetry a.1 a.2)

theorem cut_star (a : Trial n) : (cut a).IsHermitian := by
  simp [IsHermitian,cut,(symmetry_star a.1 a.2).eq]

theorem cut_idempotent (a : Trial n) : cut a * cut a = cut a := by
  unfold cut
  rw [smul_mul_assoc,mul_smul_comm,sub_mul,one_mul,mul_sub,mul_one,symmetry_sq]
  module

def diagonal (e p : Mat n) := e*p*e + (1-e)*p*(1-e)

theorem diagonal_star {e p : Mat n} (he : e.IsHermitian) (hp : p.IsHermitian) :
    (diagonal e p).IsHermitian := by
  simp [IsHermitian,diagonal,he.eq,hp.eq,Matrix.mul_assoc]

theorem diagonal_cut (a : Trial n) (p : Mat n) : diagonal (cut a) p = pinch p a := by
  have hs : symmetry a.1 a.2 = 1 - (cut a + cut a) := by
    rw [cut,← add_smul,add_halves,one_smul,sub_sub_cancel]
  suffices diagonal (cut a) p + diagonal (cut a) p = pinch p a + pinch p a by
    have h := congrArg (fun x : Mat n => (1/2 : ℝ) • x) this
    simpa only [smul_add,← add_smul,add_halves,one_smul] using h
  rw [pinch_add,hs,diagonal]
  noncomm_ring

/-- The sampled profile of a concrete compression by two complementary projections. -/
def profile {e p : Mat n} (he : e.IsHermitian) (hp : p.IsHermitian) :=
  count EMG.Reflected.upper (diagonal_star he hp).eigenvalues

theorem profile_cut (a : Trial n) {p : Mat n} (hp : p.IsHermitian) :
    profile (cut_star a) hp = closedTail hp a := by
  unfold profile closedTail
  have aux (x y : Mat n) (hx : x.IsHermitian) (hy : y.IsHermitian) (hxy : x = y) :
      hx.eigenvalues = hy.eigenvalues := by subst y; rfl
  rw [aux _ _ (diagonal_star (cut_star a) hp) (pinch_star hp a) (diagonal_cut a p)]

theorem common_cut (hn : 129 ≤ n) {m : ℕ} (hm : 0 < m)
    {κ : Type*} [Fintype κ] (c : κ → ℝ) (hc : ∑ j, |c j| ≤ 1)
    (p : κ → Mat n) (hp : ∀ j, (p j).IsHermitian) (e : ∀ j, p j*p j=p j) :
    ∃ (q : Mat n) (hq : q.IsHermitian), q*q=q ∧
      ∑ j, |c j| * sample m (profile hq (hp j)) ≤
        870015/1000000 * (∑ j, |c j| * h (matrixMean (p j))) + 1/(2*(m:ℝ)) := by
  obtain ⟨a,ha⟩ := common_sample hn hm c hc p hp e
  refine ⟨cut a,cut_star a,cut_idempotent a,?_⟩
  simpa only [profile_cut] using ha

end EffectiveMackeyGleason.FineMatrix
