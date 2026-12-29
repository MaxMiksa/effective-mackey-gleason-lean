import EffectiveMackeyGleason.TailSigned

noncomputable section
namespace EMG.Tail
open FiveAxes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε : ℝ} {m : ℕ}

theorem signed_grid (d : Data S g B ε) (hm : 0 < m)
    {f h : Fin m → X} (a : Mesh S f h) {E : X} {L : X →L[ℝ] ℝ}
    (k : ∀ i, Signed S g ε L E (h i)) :
    |avg (g ∘ f)-(g E/2-L E)-2*L (avg h)| ≤ (45/2)*ε+B/m := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have i := abs_le.mp (mesh_sum d a)
  have t := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => signed d (k j)))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,abs_le] at t
  simp only [avg,Function.comp_apply,map_smul,map_sum,smul_eq_mul,abs_le]
  have e : (m:ℝ)⁻¹ * ↑m = 1 := inv_mul_cancel₀ pos.ne'
  have b := mul_le_mul_of_nonneg_left i.1 (inv_pos.mpr pos).le
  have c := mul_le_mul_of_nonneg_left i.2 (inv_pos.mpr pos).le
  have u := mul_le_mul_of_nonneg_left t.1 (inv_pos.mpr pos).le
  have v := mul_le_mul_of_nonneg_left t.2 (inv_pos.mpr pos).le
  simp only [mul_sub,mul_add,mul_neg,← mul_assoc,show (m:ℝ)⁻¹ * 4 * m = 4 by
    rw [mul_right_comm,e,one_mul],e,one_mul] at b c u v
  rw [div_eq_mul_inv B]
  constructor <;> linarith only [b,c,u,v]

/-- The signed digit expansion and the reversed mesh use the same plane
and the same correction. Only the continuous linear term sees the limit. -/
theorem even92 (d : Data S g B ε) {p q : X} {r : Orbit X} (ref : Reflections r p q)
    (a : BinaryPath S r) (hm : 0 < m) {f h : Fin m → X} (grid : Mesh S f h)
    {E x : X} {L : X →L[ℝ] ℝ} (bits : ∀ j, Signed S g ε L E (a.bit j))
    (threshold : ∀ i, Signed S g ε L E (h i))
    (expansion : HasSum (fun j => weight j • a.bit j) x)
    {δ : ℝ} (dist : ‖x-avg h‖ ≤ δ) :
    |(g p+g q)/2-avg (g ∘ f)| ≤ 92*ε+B/m+2*‖L‖*δ := by
  have i := signed_binary d a bits expansion
  rw [reflection g ref,abs_le] at i
  have j := abs_le.mp (signed_grid d hm grid threshold)
  have k := (L.le_opNorm (x-avg h)).trans (mul_le_mul_of_nonneg_left dist (norm_nonneg L))
  rw [map_sub,Real.norm_eq_abs,abs_le] at k
  rw [abs_le]
  constructor <;> linarith only [i,j,k]

/-- Add one generic block to a previously treated union of blocks. -/
inductive Union (S : Spectrum X) (g : X → ℝ) (ε R : ℝ) (m : ℕ) :
    ℕ → Orbit X → (Fin m → X) → Prop where
  | fixed_part (x : X) (h : S.proj x) : Union S g ε R m 0 (fixed x) (fun _ => x)
  | add {n : ℕ} {p q r : Orbit X} {f t u : Fin m → X}
      (prev : Union S g ε R m n p f) (join : Pair S p q r)
      (merge : ∀ i, Pair S (fixed (f i)) (fixed (t i)) (fixed (u i)))
      (block : |mean g q-avg (g ∘ t)| ≤ 92*ε+R) :
      Union S g ε R m (n+1) r u

theorem merge_bound {a b c x y z n R : ℝ}
    (i : |a-x| ≤ n*(94*ε+R)) (j : |b-y| ≤ 92*ε+R)
    (k : |a+b-c| ≤ ε) (l : |x+y-z| ≤ ε) :
    |c-z| ≤ (n+1)*(94*ε+R) := by
  rw [abs_le] at i j k l ⊢
  constructor <;> linarith only [i,j,k,l]

theorem union_bound (d : Data S g B ε) (hm : 0 < m)
    {n : ℕ} {r : Orbit X} {f : Fin m → X} {R : ℝ} (h : Union S g ε R m n r f) :
    |mean g r-avg (g ∘ f)| ≤ n*(94*ε+R) := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  induction h with
  | fixed_part x hx =>
    simp [avg,fixed_mean,Finset.sum_const,nsmul_eq_mul,← mul_assoc,pos.ne']
  | @add n p q r f t u prev join merge block ih =>
    have a (i) : |g (f i)+g (t i)-g (u i)| ≤ ε := by
      simpa only [fixed_mean] using pair d (merge i)
    have b := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => a i))
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at b
    have c := mul_le_mul_of_nonneg_left b (inv_pos.mpr pos).le
    rw [← abs_of_pos (inv_pos.mpr pos),← abs_mul,abs_of_pos (inv_pos.mpr pos),
      inv_mul_cancel_left₀ pos.ne',abs_le] at c
    push_cast
    apply merge_bound ih block (pair d join)
    simp only [avg,Function.comp_apply,smul_eq_mul,abs_le]
    simpa only [mul_sub,mul_add] using c

theorem even282 (d : Data S g B ε) (hm : 0 < m) {p q : X} {r : Orbit X}
    {n : ℕ} (hn : n ≤ 3) {f : Fin m → X} {R : ℝ} (hr : 0 ≤ R)
    (ref : Reflections r p q) (h : Union S g ε R m n r f) :
    |(g p+g q)/2-avg (g ∘ f)| ≤ 282*ε+3*R := by
  have v := union_bound d hm h
  rw [reflection g ref] at v
  have e := d.error_nonneg
  have a : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right a (show 0 ≤ 94*ε+R by positivity)]

end EMG.Tail
