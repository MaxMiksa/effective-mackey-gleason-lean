import EffectiveMackeyGleason.TightCharge

noncomputable section
namespace EMG.TightCharge.Balanced
open Finset
open Charges (OrthogonalSums join_almost)
open scoped Classical

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Spectrum Y} {g : Y → ℝ} {b e : ℝ}

abbrev Ray (A : Spectrum Y) := {p // A.proj p}

theorem relation (d : Data A g b e) (o : OrthogonalSums A)
    (hr : Fields.Refinable A) (u : Finset (Ray A × Ray A)) (c : Ray A × Ray A → ℝ)
    (h : ∑ p ∈ u, c p • (p.1.val - p.2.val) = 0) :
    |∑ p ∈ u, c p * ((g p.1.val - g p.2.val)/2)| ≤ 18*e*∑ p ∈ u, |c p| := by
  let v := u.image Prod.fst ∪ u.image Prod.snd
  obtain ⟨s,ev,ha,ho,hp⟩ := hr v
  choose t ht he hv using fun p : ↥v => hp p.val p.property
  let P (p : ↥v) : Set Y := Charges.atomSet (t p)
  let L (p : ↥u) : ↥v := ⟨p.val.1,mem_union_left _ (mem_image_of_mem Prod.fst p.property)⟩
  let R (p : ↥u) : ↥v := ⟨p.val.2,mem_union_right _ (mem_image_of_mem Prod.snd p.property)⟩
  have eq (p : ↥v) : Charges.join s (P p) = p.val.val := by
    have ht' : s.filter (· ∈ P p) = t p := by
      ext x
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨ht p h,h⟩⟩
    unfold Charges.join
    rw [ht',he]
  have rel (a : Y) : ∑ p : ↥u, c p.val * delta (P (L p),P (R p)) a = 0 := by
    by_cases hs : a ∈ s
    · have val (p : ↥v) : (if a ∈ P p then (1:ℝ) else 0) = ev a p.val.val := by
        by_cases k : a ∈ t p
        · exact (if_pos k).trans ((hv p a hs).1 k).symm
        · exact (if_neg k).trans ((hv p a hs).2 k).symm
      simp only [delta,val]
      have z := congrArg (ev a) h
      rw [map_sum,map_zero,← sum_attach] at z
      simp only [map_smul,map_sub,smul_eq_mul] at z
      exact z
    · have none (p : ↥v) : a ∉ P p := fun h => hs (ht p h)
      simp [delta,none]
  have r := real_bound (join_almost d o s (fun a h => (ha a h).1) ho)
    (fun p : ↥u => (P (L p),P (R p))) (fun p => c p.val) rel
  simp only [half,eq] at r
  rw [← sum_attach u (fun p => c p * ((g p.1.val - g p.2.val)/2)),← sum_attach u (fun p => |c p|)]
  exact r

/-- One continuous functional for all signed differences, not a separate
choice for each central restriction. -/
theorem fit (hr : Fields.Refinable A) (o : OrthogonalSums A)
    (d : Data A g b e) :
    ∃ L : Y →L[ℝ] ℝ, ∀ p q, A.proj p → A.proj q →
      |(g p - g q)/2 - L (p-q)| ≤ 18*e := by
  obtain ⟨ν,hν⟩ := linear_fit (fun p : Ray A × Ray A => p.1.val - p.2.val)
    (fun p => (g p.1.val - g p.2.val)/2) d.error_nonneg (relation d o hr)
  have dn : Data A ν (b/2+18*e) 0 := by
    refine ⟨by linarith [d.bound_nonneg,d.error_nonneg],le_rfl,map_zero ν,?_,?_⟩
    · intro p hp
      have k := hν (⟨p,hp⟩,⟨0,A.zero⟩)
      simp only [d.zero,sub_zero] at k
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp k,abs_le.mp (d.bound p hp)]
    · intro p q _ _ _
      simp [defect]
  obtain ⟨L,hL⟩ := Fields.extend_charge dn hr
  refine ⟨L,fun p q hp hq => ?_⟩
  rw [map_sub,hL p hp,hL q hq,← map_sub]
  exact hν (⟨p,hp⟩,⟨q,hq⟩)

end EMG.TightCharge.Balanced
