import EffectiveMackeyGleason.Elimination
import EffectiveMackeyGleason.Charges

noncomputable section
namespace EMG.Sharp
open Sync Pricing Penalty Case
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Spectrum X} {g : X → ℝ} {B ε : ℝ}

theorem abelian (d : Data S g B ε) (h : Fields.Refinable S)
    (s : Charges.OrthogonalSums S) (r : RegularGraph.MSS) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (41*ε) := by
  obtain ⟨ν,z,add,err⟩ := Charges.sharp_charge (RegularGraph.routing_family r) h s g B ε d
  have e := d.error_nonneg
  have hd : Data S ν (B+41*ε) 0 := by
    refine ⟨add_nonneg d.bound_nonneg (by positivity),le_rfl,z,?_,?_⟩
    · intro p hp
      exact abs_le.mpr ⟨by linarith [(abs_le.mp (d.bound p hp)).1,(abs_le.mp (err p hp)).2],
        by linarith [(abs_le.mp (d.bound p hp)).2,(abs_le.mp (err p hp)).1]⟩
    · intro p q hp hq ho
      simp [defect,add p q hp hq ho]
  obtain ⟨φ,k⟩ := Fields.extend_charge hd h
  exact ⟨φ,fun p hp => by rw [k p hp]; exact err p hp⟩

theorem corner_average {n : ℕ} (hn : 0 < n) {u b e : ℝ} (f a : Fin n → ℝ)
    (img : |∑ j, f j| ≤ b+n*ε)
    (lift : ∀ j, |u-f j-2*a j| ≤ 2*e*ε) :
    |u - 2*(∑ j, a j)/n| ≤ (2*e+1)*ε+b/n := by
  have k := (Finset.abs_sum_le_sum_abs (fun j => u-f j-2*a j) Finset.univ).trans
    (Finset.sum_le_sum (fun j _ => lift j))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at k
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,add_mul,div_mul_cancel₀ _ hp.ne',
    div_mul_cancel₀ _ hp.ne']
  exact abs_le.mpr ⟨by linarith [(abs_le.mp k).1,(abs_le.mp img).1],
    by linarith [(abs_le.mp k).2,(abs_le.mp img).2]⟩

theorem copy_sum {n : ℕ} (d : Data S g B ε) (f : Fin n → X)
    (proj : ∀ j, S.proj (f j))
    (orth : ∀ j (t : Finset (Fin n)), j ∉ t → S.orth (f j) (∑ k ∈ t, f k)) :
    |∑ j, g (f j)| ≤ B+n*ε := by
  have aux (t : Finset (Fin n)) :
      S.proj (∑ j ∈ t, f j) ∧ |g (∑ j ∈ t, f j) - ∑ j ∈ t, g (f j)| ≤ t.card*ε := by
    induction t using Finset.induction_on with
    | empty => simp [S.zero,d.zero]
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,Finset.card_insert_of_not_mem hj]
      refine ⟨S.sum_proj (proj j) ih.1 (orth j t hj),?_⟩
      have a := d.add _ _ (proj j) ih.1 (orth j t hj)
      unfold defect at a
      push_cast
      exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp ih.2).1],
        by linarith [(abs_le.mp a).2,(abs_le.mp ih.2).2]⟩
  obtain ⟨p,h⟩ := aux Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at h
  have u := abs_le.mp (d.bound _ p)
  exact abs_le.mpr ⟨by linarith [u.1,(abs_le.mp h).2],by linarith [u.2,(abs_le.mp h).1]⟩

def CopyFamily (S : Spectrum X) (g a : X → ℝ) (K ε : ℝ) (n : ℕ) : Prop :=
  ∃ (f : Fin n → X → X) (L : Fin n → X →L[ℝ] ℝ), ∀ p, S.proj p →
    (∀ j, S.proj (f j p)) ∧
    (∀ j (t : Finset (Fin n)), j ∉ t → S.orth (f j p) (∑ k ∈ t, f k p)) ∧
    ∀ j, |a p-g (f j p)-2*L j p| ≤ 2*K*ε

theorem copy_fit {n : ℕ} {a : X → ℝ} {K : ℝ} (hn : 0 < n)
    (d : Data S g B ε) (h : CopyFamily S g a K ε n) :
    ∃ L : X →L[ℝ] ℝ, ∀ p, S.proj p → |a p-L p| ≤ (2*K+1)*ε+B/n := by
  obtain ⟨f,L,hf⟩ := h
  refine ⟨((2:ℝ)/n) • ∑ j, L j,?_⟩
  intro p hp
  obtain ⟨proj,orth,lift⟩ := hf p hp
  have hs := copy_sum d (fun j => f j p) proj orth
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact corner_average hn (fun j => g (f j p)) (fun j => L j p) hs lift

/-- Two diagonal compressions and a rectangular part with two fixed columns.
The copy search may depend on depth; the columns may not depend on the input. -/
structure ProperData (i : Case) (S : Spectrum X) (g : X → ℝ) (B ε : ℝ) where
  left : X → ℝ
  right : X → ℝ
  side : X → ℝ
  split : ∀ p, S.proj p → |g p-left p-right p-side p| ≤ 5*(bill i).pair*ε
  copies : ∀ n : ℕ, 0 < n → ∀ a ∈ ({left,right} : Set (X → ℝ)),
    CopyFamily S g a (odd i 1 (large i)) ε n
  col : Bool → X → ℝ
  norm : X → ℝ
  half : ∀ p, S.proj p → norm p ≤ 1/2
  two : ∀ p, S.proj p →
    |side p-col true p-col false p| ≤ (6*41+8*(bill i).row)*ε*norm p
  fit : ∀ j, ∃ L : X →L[ℝ] ℝ, ∀ p, S.proj p → |col j p-L p| ≤ large i*ε*norm p

theorem infinite (i : Case) (data : Data S g B ε) (h : ProperData i S g B ε) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ ((bill i).infinite*ε) := by
  obtain ⟨φ,d,b,m⟩ := Fields.best_exists data
  have ne := data.error_nonneg
  have hp : 0 ≤ (6*41+8*(bill i).row+2*large i)*ε := by
    apply mul_nonneg _ ne
    cases i <;> norm_num [large,bill]
  obtain ⟨L,l⟩ := h.fit true
  obtain ⟨R,r⟩ := h.fit false
  have est (n : ℕ) (hn : 0 < n) : d ≤ proper i*ε+2*B/n := by
    obtain ⟨A,u⟩ := copy_fit hn data (h.copies n hn _ (Set.mem_insert _ _))
    obtain ⟨C,v⟩ := copy_fit hn data (h.copies n hn _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    apply m (A+C+L+R)
    intro p k
    simp only [ContinuousLinearMap.add_apply]
    have t := mul_le_mul_of_nonneg_left (h.half p k) hp
    unfold proper
    rw [mul_div_assoc (2:ℝ) B]
    have a := abs_le.mp (h.split p k)
    have x := abs_le.mp (u p k)
    have y := abs_le.mp (v p k)
    have w := abs_le.mp (h.two p k)
    have o := abs_le.mp (l p k)
    have q := abs_le.mp (r p k)
    exact abs_le.mpr ⟨by linarith only [t,a.1,x.1,y.1,w.1,o.1,q.1],
      by linarith only [t,a.2,x.2,y.2,w.2,o.2,q.2]⟩
  have cap : d ≤ proper i*ε := by
    by_contra! bad
    obtain ⟨n,hn⟩ := exists_nat_gt (2*B/(d-proper i*ε))
    have nb := data.bound_nonneg
    have pos := sub_pos.mpr bad
    have npos : 0 < (n:ℝ) := (show 0 ≤ 2*B/(d-proper i*ε) by positivity).trans_lt hn
    have t := (div_lt_iff₀ npos).mpr
      (show 2*B < (d-proper i*ε)*n by rw [mul_comm (d-proper i*ε)];exact (div_lt_iff₀ pos).mp hn)
    linarith [est n (by exact_mod_cast npos)]
  exact ⟨φ,fun p k => (b p k).trans (cap.trans (mul_le_mul_of_nonneg_right (proper_price i).2 ne))⟩

theorem spectral (i : Case) (d : Data S g B ε) (φ : X →L[ℝ] ℝ)
    (h : Fits S g φ ((bill i).global*ε)) :
    ‖φ‖ ≤ 2*(B+(bill i).global*ε) ∧ MaxBound (lift S g) ((bill i).spectral*ε) := by
  have he := d.error_nonneg
  have hp : 0 ≤ (bill i).global*ε := mul_nonneg (by cases i <;> norm_num [bill]) he
  refine ⟨fit_norm d hp h,?_⟩
  intro x y
  have a (z) := abs_le.mp (spectral_transfer d φ hp z
    (fun n => h _ (S.is_digit z n)) (fun n => h _ (S.is_digit (-z) n)))
  have u := a (x+y)
  rw [map_add] at u
  have l := mul_le_mul_of_nonneg_left (le_max_left ‖x‖ ‖y‖) hp
  have r := mul_le_mul_of_nonneg_left (le_max_right ‖x‖ ‖y‖) hp
  have n := mul_le_mul_of_nonneg_left (norm_add_le x y) hp
  rw [← (total_price i).2]
  unfold defect
  exact abs_le.mpr ⟨by linarith only [u.1,(a x).2,(a y).2,l,r,n],
    by linarith only [u.2,(a x).1,(a y).1,l,r,n]⟩

end EMG.Sharp
