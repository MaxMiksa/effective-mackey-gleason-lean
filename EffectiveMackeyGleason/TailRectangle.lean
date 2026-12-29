import EffectiveMackeyGleason.TailDilation

noncomputable section
namespace EMG.Tail
variable {X Y D Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  [Module ℝ D] [OrderedSMul ℝ D] {S : Spectrum X}
  {H : Dilation S D} {g : X → ℝ} {B ε : ℝ}

/-- The tested projections and their support reductions. A mixed column
has half the compression of the support projection. The fresh column
is chosen separately for each of the two mixed columns. -/
structure Reduction (E : Effects H Y) (test : X → Prop) where
  core : X → Prop
  small : ∀ p, test p → ‖E.entry (H.read p)‖ ≤ 1
  split : ∀ p, test p → ∃ a b, core a ∧ S.proj a ∧ S.proj b ∧ E.null b ∧
    S.orth a b ∧ p = a+b ∧ E.entry (H.read b) = 0
  mix : ∀ a, core a → ∃ t u c, S.proj t ∧ S.proj u ∧ S.orth t u ∧ S.proj c ∧
    E.null c ∧ S.orth a c ∧ a+c = t+u ∧ H.read t = (2:ℝ)⁻¹ • H.read a ∧
    H.read u = (2:ℝ)⁻¹ • H.read a
  spare : ∀ a t, core a → S.proj t → H.read t = (2:ℝ)⁻¹ • H.read a →
    ∃ v, H.good v ∧ S.orth t v ∧ H.read v = halfCell E.cell (-E.entry (H.read a))

variable {E : Effects H Y} {test : X → Prop}

theorem recover_entry (r : Reduction E test) {p : X} (hp : test p) :
    Recovery E.chart p (E.entry (H.read p)) := by
  have hx := r.small _ hp
  obtain ⟨a,b,h,ha,hb,z,o,e,k⟩ := r.split _ hp
  obtain ⟨t,u,c,ht,hu,ot,hc,zc,oc,s,i,j⟩ := r.mix _ h
  have eq : E.entry (H.read p) = E.entry (H.read a) := by
    rw [e,map_add,map_add,k,add_zero]
  rw [eq] at hx ⊢
  have aux (y) (hy : S.proj y) (m : H.read y = (2:ℝ)⁻¹ • H.read a) :
      ∃ v, E.chart.half (-E.entry (H.read a)) v ∧ Cancel S E.null y v := by
    obtain ⟨v,hv,w,hread⟩ := r.spare _ _ h hy m
    refine ⟨v,⟨by simpa using hx,hv,hread⟩,hy,H.proj _ hv,w,
      E.separate _ (S.sum_proj hy (H.proj _ hv) w) ?_⟩
    rw [map_add,map_add,m,hread,halfCell,map_smul,map_smul,E.linear,smul_neg,add_neg_cancel]
  obtain ⟨v,hv,cv⟩ := aux t ht i
  obtain ⟨w,hw,cw⟩ := aux u hu j
  exact ⟨hx,a,b,t,u,v,w,hb,z,o,e,⟨ha,ht,hu,ot,c,hc,zc,oc,s⟩,hv,cv,hw,cw⟩

/-- A single bounded functional on the rectangle. The ambient space
supplies transport; only a contractive retract is required for the
rectangle. The only prescribed lifts involve at most two columns. -/
theorem rectangle_of_transport (d : Data S g B ε)
    (transport : SharpCapacity.Transport Z)
    (incl : Y →L[ℝ] Z) (cut : Z →L[ℝ] Y) (left : ∀ y, cut (incl y) = y)
    (up : ∀ y, ‖incl y‖ ≤ ‖y‖) (down : ∀ z, ‖cut z‖ ≤ ‖z‖)
    (T F : Reflection S) (comm : ∀ p, T.act (F.act p) = F.act (T.act p))
    (null : ∀ p, S.proj p → E.null p → T.act p = p ∨ F.act p = p)
    (flip : ∀ p, S.proj p → E.flip p = F.act p) (r : Reduction E test) :
    ∃ L : Y →L[ℝ] ℝ, ‖L‖ ≤ 2*B+140*ε ∧
      ∀ p, test p → |both g T.act F.act p-L (E.entry (H.read p))| ≤ 147*ε := by
  have flow := retract (flows_of_transport transport) le_rfl incl cut left up down
  obtain ⟨L,hL,fit⟩ := double_odd_fit flow d T F E.chart comm null flip
  exact ⟨L,hL,fun p hp => fit _ _ (recover_entry r hp)⟩

end EMG.Tail
