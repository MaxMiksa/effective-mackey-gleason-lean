import EffectiveMackeyGleason.RealizeProgram
import EffectiveMackeyGleason.DifferentialSpectral

noncomputable section
namespace EMG.Realize
open Matrix Finset Differential
open scoped Matrix.L2OpNorm
variable {n : ℕ}
set_option maxHeartbeats 1200000

def Swaps (n : ℕ) :=
  ∀ p q : Point n, q.val.rank = p.val.rank → Commute p.val q.val →
    ∃ e : Point n, flipAt e q.val = p.val

abbrev Support (p : Point n) := {i // p.property.1.eigenvalues i ≠ 0}

theorem one_on_support (p : Point n) (i : Support p) :
    p.property.1.eigenvalues i.val = 1 := by
  let h := p.property.1
  have eq := rot_mul h.eigenvectorUnitary p.val p.val
  rw [p.property.2,spectral h] at eq
  unfold Differential.diag at eq
  rw [diagonal_mul_diagonal] at eq
  have e := congrFun (diagonal_injective eq) i.val
  rw [← Complex.ofReal_mul,Complex.ofReal_inj] at e
  exact mul_left_cancel₀ i.property ((mul_one _).trans e).symm

def link {p q : Point n} (e : Support p ≃ Support q) : Space n :=
  fun i j => if h : p.property.1.eigenvalues i ≠ 0 then
    if (e ⟨i,h⟩).val = j then 1 else 0 else 0

theorem link_star {p q : Point n} (e : Support p ≃ Support q) :
    star (link e) = link e.symm := by
  ext i j : 2
  rw [Matrix.star_apply]
  by_cases hi : q.property.1.eigenvalues i ≠ 0
  · by_cases hj : p.property.1.eigenvalues j ≠ 0
    · have iff : (e ⟨j,hj⟩).val = i ↔ (e.symm ⟨i,hi⟩).val = j := by
        constructor
        · intro h
          have h' : e ⟨j,hj⟩ = ⟨i,hi⟩ := Subtype.ext h
          exact congrArg Subtype.val (e.symm_apply_eq.mpr h'.symm)
        · intro h
          have h' : e.symm ⟨i,hi⟩ = ⟨j,hj⟩ := Subtype.ext h
          exact congrArg Subtype.val (e.apply_eq_iff_eq_symm_apply.mpr h'.symm)
      simp [link,hi,hj,iff]
    · have h : (e.symm ⟨i,hi⟩).val ≠ j := fun h =>
        hj (h ▸ (e.symm ⟨i,hi⟩).property)
      simp [link,hi,hj,h]
  · by_cases hj : p.property.1.eigenvalues j ≠ 0
    · have h : (e ⟨j,hj⟩).val ≠ i := fun h => hi (h ▸ (e ⟨j,hj⟩).property)
      simp [link,hi,hj,h]
    simp [link,hi,hj]

theorem link_range {p q : Point n} (e : Support p ≃ Support q) :
    link e * star (link e) = Differential.diag p.property.1.eigenvalues := by
  ext i j : 2
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply]
  by_cases hi : p.property.1.eigenvalues i ≠ 0
  · by_cases hj : p.property.1.eigenvalues j ≠ 0
    · by_cases h : i = j
      · subst j
        have v := one_on_support p ⟨i,hi⟩
        simp only [link,dif_pos hi,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
          if_true,star_one,Differential.diag,diagonal_apply_eq]
        change p.property.1.eigenvalues i = 1 at v
        simp [v]
      have t : (e ⟨j,hj⟩).val ≠ (e ⟨i,hi⟩).val :=
        fun a => h (congrArg Subtype.val (e.injective (Subtype.ext a))).symm
      simp [link,hi,hj,ite_mul,Differential.diag,h,t,Ne.symm t]
    · have h : i ≠ j := fun a => hj (a ▸ hi)
      simp [link,hj,Differential.diag,h]
  · by_cases h : i = j
    · subst j
      simp [link,hi,Differential.diag,not_ne_iff.mp hi]
    simp [link,hi,Differential.diag,h]

def bridge {p q : Point n} (e : Support p ≃ Support q) :=
  p.property.1.eigenvectorUnitary.val * link e * star q.property.1.eigenvectorUnitary.val

theorem bridge_star {p q : Point n} (e : Support p ≃ Support q) :
    star (bridge e) = bridge e.symm := by
  simp only [bridge,Matrix.star_mul,star_star,link_star,Matrix.mul_assoc]

theorem bridge_range {p q : Point n} (e : Support p ≃ Support q) :
    bridge e * star (bridge e) = p.val := by
  let u : U n := p.property.1.eigenvectorUnitary
  let v : U n := q.property.1.eigenvectorUnitary
  change u.val * link e * star v.val * star (u.val * link e * star v.val) = _
  rw [Matrix.star_mul,Matrix.star_mul,star_star]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star v.val) v.val, su,Matrix.one_mul,
    ← Matrix.mul_assoc (link e),link_range,← spectral p.property.1]
  exact (by rw [← Matrix.mul_assoc]; exact back_rot u p.val)

theorem equivalent (p q : Point n) (h : p.val.rank = q.val.rank) :
    ∃ v : Space n, v * star v = p.val ∧ star v * v = q.val := by
  rw [p.property.1.rank_eq_card_non_zero_eigs,q.property.1.rank_eq_card_non_zero_eigs] at h
  let e : Support p ≃ Support q := Fintype.equivOfCardEq h
  exact ⟨bridge e,bridge_range e,by simpa only [bridge_star,Equiv.symm_symm] using bridge_range e.symm⟩

end EMG.Realize
