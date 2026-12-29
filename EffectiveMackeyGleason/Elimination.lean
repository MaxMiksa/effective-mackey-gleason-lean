import EffectiveMackeyGleason.SharpBounds

noncomputable section
namespace EMG.Sync
open Pricing Sharp Penalty
variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : I → X} {f : I → ℝ} {N : ℕ} {d ε a t w : ℝ}

def Lower (p : I → X) (f : I → ℝ) (d : ℝ) :=
  ∀ (φ : X →L[ℝ] ℝ) (b : ℝ), (∀ i, |f i - φ (p i)| ≤ b) → d ≤ b

/-- Mesh and operator bounds are allowed to depend on the tolerance
of the corner selection but not on the input table. -/
def ArbitraryMesh (p : I → X) (f : I → ℝ) (N : ℕ) (w a t : ℝ) :=
  ∃ L z : ℝ, 0 ≤ L ∧ 0 ≤ z ∧ ∀ δ : ℝ, 0 < δ →
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ δ ∧ Nonempty (Plan p f N w L a z t r)

theorem distance (best : Lower p f d) (hd : 0 ≤ d) (b : ∀ i, |f i| ≤ d)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (ht : 0 ≤ t) (m : ArbitraryMesh p f N w a t) :
    d ≤ N*a+2.02*ratio^N*w/2+t := by
  obtain ⟨L,z,hl,hz,k⟩ := m
  let A : ℝ := N*a+2.02*ratio^N*w/2+t
  let B : ℝ := N*(z+L*(N+1)) + 4.04*N*w+L*(N+1)
  have hp : 0 < ratio := by norm_num [ratio]
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  by_contra! h
  change A < d at h
  let δ := (d-A)/(B+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨r,hr,hrδ,⟨s⟩⟩ := k δ hδ
  obtain ⟨φ,e⟩ := local_separator p f b hd
    (show 0 ≤ A+B*δ by positivity) hδ (fun l hl' v => iterate s hl hw ha hz ht hr hrδ l hl' v)
  have u : δ*(B+1) = d-A := div_mul_cancel₀ _ (by positivity)
  linarith only [best φ _ e,hδ,u]

theorem finite (i : Case) (best : Lower p f d) (hd : 0 ≤ d) (b : ∀ j, |f j| ≤ d)
    (he : 0 ≤ ε) (hw : 0 ≤ w) (mass : w ≤ 2*d+164*ε)
    (plans : ∀ ξ : ℝ, 0 < ξ → ArbitraryMesh p f 15 w (step i*ε)
      ((2*pin i+2*41+3)*ε + 404*ξ)) :
    d ≤ (bill i).finite*ε := by
  apply absorb i he
  obtain ⟨hs,hp,_⟩ := prices_nonneg i
  have cap (ξ : ℝ) (hξ : 0 < ξ) :
      d ≤ 15*step i*ε+fraction*(2*d+164*ε)/2+(2*pin i+2*41+3)*ε+404*ξ := by
    have k := distance best hd b hw (mul_nonneg hs he) (by positivity) (plans ξ hξ)
    have u := mul_le_mul_of_nonneg_left mass discount.1.le
    unfold fraction c at u ⊢
    push_cast at k
    linarith only [k,u]
  by_contra! h
  have e := sub_pos.mpr h
  specialize cap (_ / 808) (div_pos e (by norm_num))
  linarith

theorem low (i : Case) (best : Lower p f d) (hd : 0 ≤ d) (b : ∀ j, |f j| ≤ d)
    (he : 0 ≤ ε) (plans : ArbitraryMesh p f 2 0
      ((odd i 2 (little i)+2*(bill i).pair)*ε) (41*ε)) :
    d ≤ (bill i).low*ε := by
  have k := distance best hd b le_rfl (mul_nonneg (prices_nonneg i).2.2 he)
    (by positivity) plans
  push_cast at k
  have u := mul_le_mul_of_nonneg_right (low_price i).2 he
  unfold minor at u
  linarith only [k,u]

variable {S : Spectrum X} {g : X → ℝ} {B : ℝ}

theorem residual (d : Data S g B ε) :
    ∃ (φ : X →L[ℝ] ℝ) (r : ℝ), 0 ≤ r ∧ NearOn S.proj g φ r ∧
      Data S (Fields.residual g φ) r ε ∧
      Lower (fun p : {p // S.proj p} => p.val) (fun p => Fields.residual g φ p.val) r := by
  obtain ⟨φ,r,h,m⟩ := Fields.best_exists d
  refine ⟨φ,r,(abs_nonneg _).trans (h 0 S.zero),h,Fields.subtract_data d h,?_⟩
  intro ψ u k
  apply m (φ+ψ)
  intro p hp
  simpa only [Fields.residual,ContinuousLinearMap.add_apply,sub_add_eq_sub_sub] using k ⟨p,hp⟩

theorem fit_finite (i : Case) (data : Data S g B ε)
    (cuts : ∀ (φ : X →L[ℝ] ℝ) (r : ℝ), Data S (Fields.residual g φ) r ε →
      ∃ w : ℝ, 0 ≤ w ∧ w ≤ 2*r+164*ε ∧ ∀ ξ : ℝ, 0 < ξ →
      ArbitraryMesh (fun p : {p // S.proj p} => p.val) (fun p => Fields.residual g φ p.val)
        15 w (step i*ε) ((2*pin i+2*41+3)*ε+404*ξ)) :
    ∃ φ : X →L[ℝ] ℝ, NearOn S.proj g φ ((bill i).finite*ε) := by
  obtain ⟨φ,r,hr,h,d,k⟩ := residual data
  obtain ⟨w,hw,m,z⟩ := cuts φ r d
  have cap := finite i k hr (fun j => d.bound _ j.property) data.error_nonneg hw m z
  exact ⟨φ,fun p hp => (h p hp).trans cap⟩

theorem fit_low (i : Case) (data : Data S g B ε)
    (cuts : ∀ (φ : X →L[ℝ] ℝ) (r : ℝ), Data S (Fields.residual g φ) r ε →
      ArbitraryMesh (fun p : {p // S.proj p} => p.val) (fun p => Fields.residual g φ p.val)
        2 0 ((odd i 2 (little i)+2*(bill i).pair)*ε) (41*ε)) :
    ∃ φ : X →L[ℝ] ℝ, NearOn S.proj g φ ((bill i).low*ε) := by
  obtain ⟨φ,r,hr,h,d,k⟩ := residual data
  have cap := low i k hr (fun j => d.bound _ j.property) data.error_nonneg (cuts φ r d)
  exact ⟨φ,fun p hp => (h p hp).trans cap⟩

end EMG.Sync
