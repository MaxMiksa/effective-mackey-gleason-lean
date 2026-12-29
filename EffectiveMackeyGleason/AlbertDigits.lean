import EffectiveMackeyGleason.AlbertFields

/-! Clopen threshold peeling for diagonal and one-entry fields. -/

noncomputable section
namespace EMG.Jordan.Albert
variable {Y O : Type*} [TopologicalSpace Y] [NormedAddCommGroup O] [NormedSpace ℝ O]

def Extreme (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ U : Set Y, IsOpen U → IsOpen (closure U)

theorem threshold (h : Extreme Y) {f : Y → ℝ} (hf : Continuous f) (r : ℝ) :
    ∃ S : Set Y, IsClopen S ∧ (∀ t ∈ S, r ≤ f t) ∧ ∀ t ∉ S, f t ≤ r := by
  let U := {t | r < f t}
  refine ⟨closure U, ⟨isClosed_closure,h U (isOpen_lt continuous_const hf)⟩,?_,?_⟩
  · exact fun _ ht => closure_minimal (show U ⊆ {t | r ≤ f t} from
      fun t hx => (show r < f t from hx).le) (isClosed_le continuous_const hf) ht
  · exact fun _ ht => le_of_not_gt fun hx => ht (subset_closure hx)

theorem digit (h : Extreme Y) {f : C(Y,ℝ)} {r : ℝ}
    (hf : ∀ t, f t ∈ Set.Icc 0 r) :
    ∃ b : C(Y,ℝ), (∀ t, b t = 0 ∨ b t = 1) ∧
      ∀ t, f t - (r/2) * b t ∈ Set.Icc 0 (r/2) := by
  obtain ⟨S,hs,hi,ho⟩ := threshold h f.continuous (r/2)
  refine ⟨⟨S.indicator (fun _ => (1:ℝ)),hs.continuous_indicator continuous_const⟩,?_,?_⟩
  · intro t
    by_cases ht : t ∈ S <;> simp [ht]
  · intro t
    obtain ⟨l,u⟩ := hf t
    by_cases ht : t ∈ S
    · simp [ht,Set.mem_Icc]
      constructor <;> linarith [hi t ht]
    · simpa [ht,Set.mem_Icc] using And.intro l (ho t ht)

variable [CompactSpace Y]

def box (r : ℝ) : Set (FieldSpace Y O) :=
  {z | z.2 = 0 ∧ ∀ i t, z.1 i t ∈ Set.Icc 0 r}

theorem diagonalBudget (h : Extreme Y) {z : FieldSpace Y O} (hz : z ∈ box 1) :
    z ∈ closure {w | Budget bits 1 w} := by
  suffices z ∈ closure {w | Budget bits ((1:ℝ)*1) w} by simpa
  refine peelClosure box 1 zero_le_one ?_ ?_ zero_le_one hz
  · rintro t ht z ⟨e,b⟩
    rw [Prod.norm_def,e,norm_zero]
    refine max_le ((pi_norm_le_iff_of_nonneg ht).mpr fun i =>
      (ContinuousMap.norm_le _ ht).mpr fun y => ?_) ht
    rw [Real.norm_of_nonneg (b i y).1]
    exact (b i y).2
  · rintro t ht x ⟨e,b⟩
    choose d hd hr using fun i => digit h (b i)
    let p : FieldSpace Y O := (d,0)
    have hp : p ∈ bits := ⟨rfl,hd⟩
    refine ⟨x-(t/2) • p,⟨?_,?_⟩,?_⟩
    · simp [p,e]
    · exact hr
    · rw [sub_sub_cancel,one_mul]
      simpa only [abs_of_nonneg (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2))] using Budget.atom hp (t/2)

variable [T2Space Y] [ProperSpace O]

theorem vectorDigit (h : Extreme Y) (e : O) (he : ‖e‖ = 1)
    {x : C(Y,O)} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) :
    ∃ u : C(Y,O), binary u ∧ (∀ t, ∃ a : ℝ, u t = a • x t) ∧ ‖x-(r/2) • u‖ ≤ r/2 := by
  by_cases k : r = 0
  · subst r
    exact ⟨0,fun t => Or.inl (by simp),fun t => ⟨0,by simp⟩,by simpa using hx⟩
  obtain ⟨v,hv,ev⟩ := polar h (⊤ : Submodule ℝ O) (by simp) e he (by simp)
    x.continuous (by simp)
  obtain ⟨S,hs,hi,ho⟩ := threshold h x.continuous.norm (r/2)
  let u : C(Y,O) := ⟨S.indicator v,hs.continuous_indicator hv⟩
  have small (t : Y) := (x.norm_coe_le_norm t).trans hx
  have pos (t : Y) (ht : t ∈ S) : 0 < ‖x t‖ := by
    exact lt_of_lt_of_le (half_pos (lt_of_le_of_ne hr (Ne.symm k))) (hi t ht)
  refine ⟨u,?_,?_,(ContinuousMap.norm_le _ (div_nonneg hr (by norm_num))).mpr ?_⟩
  · intro t
    by_cases ht : t ∈ S <;> simp [u,ht,(ev t).1]
  · intro t
    by_cases ht : t ∈ S
    · refine ⟨‖x t‖⁻¹,?_⟩
      simp only [u,ContinuousMap.coe_mk,Set.indicator_of_mem ht]
      exact (inv_smul_smul₀ (pos t ht).ne' (v t)).symm.trans
        (congrArg (fun z => ‖x t‖⁻¹ • z) (ev t).2.2.symm)
    · exact ⟨0,by simp [u,ht]⟩
  · intro t
    by_cases ht : t ∈ S
    · simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,u,ContinuousMap.coe_mk,
        Set.indicator_of_mem ht]
      rw [(ev t).2.2,← sub_smul,norm_smul,(ev t).1,mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr (hi t ht))]
      linarith [small t]
    · simpa [u,ht] using ho t ht

theorem signedBudget (h : Extreme Y) (e : O) (he : ‖e‖ = 1) (i : Fin 3) (x : C(Y,O)) :
    slot i x ∈ closure {z | Budget (ray i x) (2*‖x‖) z} := by
  let D := fun r : ℝ => {z : FieldSpace Y O | ∃ y : C(Y,O), ‖y‖ ≤ r ∧
    (∀ t, ∃ a : ℝ, y t = a • x t) ∧ z = slot i y}
  refine peelClosure D 2 (by norm_num) ?_ ?_ (norm_nonneg x)
    ⟨x,le_rfl,fun _ => ⟨1,by simp⟩,rfl⟩
  · rintro t ht _ ⟨y,hy,_,rfl⟩
    rw [Prod.norm_def]
    refine max_le (by change ‖(0 : Fin 3 → C(Y,ℝ))‖ ≤ t; simpa)
      ((pi_norm_le_iff_of_nonneg ht).mpr ?_)
    intro j
    rw [slot_apply]
    split
    · exact hy
    · simpa
  · rintro t ht _ ⟨y,hy,hyx,rfl⟩
    obtain ⟨u,hu,huy,hr⟩ := vectorDigit h e he ht hy
    have ux (s : Y) : ∃ a : ℝ, u s = a • x s := by
      obtain ⟨b,hb⟩ := huy s
      obtain ⟨a,ha⟩ := hyx s
      exact ⟨b*a,by rw [hb,ha,smul_smul]⟩
    have pos : corner i u ∈ ray i x := ⟨u,hu,ux,rfl⟩
    have neg : corner i (-u) ∈ ray i x := by
      refine ⟨-u,fun s => by simpa using hu s,fun s => ?_,rfl⟩
      obtain ⟨a,ha⟩ := ux s
      exact ⟨-a,by simp [ha]⟩
    refine ⟨slot i (y-(t/2) • u),⟨_,hr,?_,rfl⟩,?_⟩
    · intro s
      obtain ⟨a,ha⟩ := hyx s
      obtain ⟨b,hb⟩ := ux s
      exact ⟨a-t/2*b,by simp [ha,hb,sub_smul,smul_smul]⟩
    · rw [← map_sub,sub_sub_cancel,map_smul,← corner_sub,smul_sub,sub_eq_add_neg,← neg_smul]
      simpa only [abs_neg,abs_of_nonneg (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)),two_mul] using
        (Budget.atom pos (t/2)).add (Budget.atom neg (-(t/2)))

end EMG.Jordan.Albert
