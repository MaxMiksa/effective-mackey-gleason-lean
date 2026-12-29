import EffectiveMackeyGleason.SharpAssembly
import EffectiveMackeyGleason.SharedCosts
import EffectiveMackeyGleason.PeelingBands

noncomputable section
namespace EMG.Panel
open SharedCosts
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {g : X → ℝ} {B ε b c d : ℝ}


/-- On the grid the moving and fixed coordinates read the same signed test. -/
structure Chart (P : X → Prop) (g : X → ℝ) (mode : Bool) (L ε : ℝ) where
  base : X →L[ℝ] ℝ
  fixed : Fin 3 → X →L[ℝ] ℝ
  moving : X → Fin 3 → X →L[ℝ] ℝ
  model : ∀ x, P x → |g x - base x - ∑ j, moving x j x| ≤ symmetricThree mode*ε
  mesh : ∀ x, P x → ∀ j, x ∈ closure {y | ∃ (n : ℕ) (y' : Fin n → X)
    (w t : Fin n → ℝ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ y = ∑ k, w k • y' k ∧
      ∀ k, |moving x j (y' k) - t k| ≤ 18*ε ∧ |t k - fixed j (y' k)| ≤ L*ε}

variable {mode : Bool} {L : ℝ} {P : X → Prop}

theorem compare (a : Chart P g mode L ε) (x : X) (hx : P x) (j : Fin 3) :
    |a.moving x j x - a.fixed j x| ≤ (18+L)*ε := by
  have cl : IsClosed {y | |a.moving x j y - a.fixed j y| ≤ (18+L)*ε} :=
    isClosed_le ((a.moving x j).continuous.sub (a.fixed j).continuous).abs continuous_const
  refine closure_minimal ?_ cl (a.mesh x hx j)
  rintro _ ⟨n,u,w,t,pos,tot,rfl,e⟩
  simp only [Set.mem_setOf_eq,map_sum,map_smul,smul_eq_mul,← Finset.sum_sub_distrib,← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k, w k * ((18+L)*ε) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (pos k)]
      apply mul_le_mul_of_nonneg_left _ (pos k)
      rw [add_mul]
      exact (abs_sub_le _ (t k) _).trans (add_le_add (e k).1 (e k).2)
    _ = _ := by rw [← Finset.sum_mul,tot,one_mul]

theorem three_fit (a : Chart P g mode L ε) :
    ∃ φ : X →L[ℝ] ℝ, ∀ x, P x → |g x-φ x| ≤ (symmetricThree mode+3*(18+L))*ε := by
  refine ⟨a.base+∑ j, a.fixed j,fun x hx => ?_⟩
  have k := (Finset.abs_sum_le_sum_abs (fun j => a.moving x j x-a.fixed j x) Finset.univ).trans
    (Finset.sum_le_sum (fun j _ => compare a x hx j))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at k
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
  have u := abs_le.mp (a.model x hx)
  exact abs_le.mpr ⟨by linarith only [u.1,(abs_le.mp k).1],
    by linarith only [u.2,(abs_le.mp k).2]⟩

theorem four_fit (H : Peeling.Band S g 3 c (2*c+8) ε) :
    ∃ φ, Fits S g φ ((12*c+59)*ε) := by
  convert Peeling.band_fit H using 4
  push_cast
  ring

structure Proper (S : Spectrum X) (g : X → ℝ) (d ε : ℝ) where
  left : X → ℝ
  right : X → ℝ
  col : Bool → X → ℝ
  split : ∀ p, S.proj p → |g p-left p-right p-col true p-col false p| ≤ (2*(92+2)+1)*ε
  copies : ∀ n : ℕ, 0 < n → ∀ a ∈ ({left,right} : Set (X → ℝ)),
    Sharp.CopyFamily S g a d ε n
  fixed : Bool → X →L[ℝ] ℝ
  pieces : ∀ j p, S.proj p → ∃ u v, p = u+v ∧
    ∃ s t : ℝ, |col j p-s-t| ≤ ε ∧
      |s-fixed j u| ≤ 3*d*ε ∧ |t-fixed j v| ≤ 3*d*ε

theorem column (h : Proper S g d ε) (j : Bool) (p : X) (hp : S.proj p) :
    |h.col j p-h.fixed j p| ≤ (6*d+1)*ε := by
  obtain ⟨u,v,e,s,t,a,b,c⟩ := h.pieces j p hp
  rw [show h.fixed j p = h.fixed j u+h.fixed j v by rw [← map_add,← e]]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,(abs_le.mp b).1,(abs_le.mp c).1],
    by linarith only [(abs_le.mp a).2,(abs_le.mp b).2,(abs_le.mp c).2]⟩

theorem infinite (data : Data S g B ε) (h : Proper S g d ε) :
    ∃ φ, Fits S g φ ((16*d+193)*ε) := by
  obtain ⟨φ,D,best,m⟩ := Fields.best_exists data
  have est (n : ℕ) (hn : 0 < n) : D ≤ (16*d+193)*ε+2*B/n := by
    obtain ⟨A,u⟩ := Sharp.copy_fit hn data (h.copies n hn _ (Set.mem_insert _ _))
    obtain ⟨C,v⟩ := Sharp.copy_fit hn data (h.copies n hn _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    apply m (A+C+h.fixed true+h.fixed false)
    intro p k
    simp only [ContinuousLinearMap.add_apply]
    rw [mul_div_assoc (2:ℝ) B]
    have a := abs_le.mp (h.split p k)
    have x := abs_le.mp (u p k)
    have y := abs_le.mp (v p k)
    have o := abs_le.mp (column h true p k)
    have q := abs_le.mp (column h false p k)
    exact abs_le.mpr ⟨by linarith only [a.1,x.1,y.1,o.1,q.1],
      by linarith only [a.2,x.2,y.2,o.2,q.2]⟩
  suffices cap : D ≤ (16*d+193)*ε from ⟨φ,fun p k => (best p k).trans cap⟩
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (2*B/(D-(16*d+193)*ε))
  have nb := data.bound_nonneg
  have pos := sub_pos.mpr bad
  have npos : 0 < (n:ℝ) := (show 0 ≤ 2*B/(D-(16*d+193)*ε) by positivity).trans_lt hn
  have t := (div_lt_iff₀ npos).mpr
    (show 2*B < (D-(16*d+193)*ε)*n by rw [mul_comm (D-_)];exact (div_lt_iff₀ pos).mp hn)
  linarith [est n (by exact_mod_cast npos)]

end EMG.Panel
