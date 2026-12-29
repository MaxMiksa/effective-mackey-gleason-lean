import EffectiveMackeyGleason.SharedPole

/-! Passing from real slices to local oscillation, and stability of the common normal. -/
noncomputable section
namespace EMG.SharedLine
open Poles Real

variable {Y : Type*} [MetricSpace Y] {T : Y → Y → Y → Prop}
    {X : Type*} [MetricSpace X] {P : Plane X} {f : Y → ℝ} {B R : ℝ}

/-- Incidence properties suffice; no differentiability of a choice of frames is needed. -/
structure Incidence (T : Y → Y → Y → Prop) : Prop where
  closed : IsClosed {v : Y × Y × Y | T v.1 v.2.1 v.2.2}
  swap : ∀ x y n, T x y n → T y x n
  same : ∀ x y z n, T x y n → T x z n → y = z
  exists_pair : ∀ a b, ∃ c d m, T a c m ∧ T b d m
  normal : ∀ x y z w n c d m, T x y n → T z w n → x ≠ z → T x c m → T z d m → n = m

theorem Incidence.completion [CompactSpace Y] (G : Incidence T) : Completion T := by
  refine ⟨G.swap,G.same,?_⟩
  intro x y z w n i j ne δ hδ
  let bad : Set ((Y × Y) × (Y × Y × Y)) := {u |
    T u.1.1 u.2.1 u.2.2.2 ∧ T u.1.2 u.2.2.1 u.2.2.2 ∧
      δ ≤ max (dist y u.2.1) (dist w u.2.2.1)}
  have closed : IsClosed bad := by
    exact (G.closed.preimage (continuous_fst.fst.prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd.snd))).inter
       ((G.closed.preimage (continuous_fst.snd.prodMk
        (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd))).inter
         (isClosed_le continuous_const ((continuous_const.dist continuous_snd.fst).max
          (continuous_const.dist continuous_snd.snd.fst))))
  have good : (x,z) ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨⟨a,b⟩,c,d,m⟩,⟨k,l,h⟩,eq⟩
    change (a,b) = (x,z) at eq
    cases eq
    change T x c m at k
    change T z d m at l
    change δ ≤ max (dist y c) (dist w d) at h
    have e := G.normal _ _ _ _ _ _ _ _ i j ne k l
    subst m
    rw [← G.same _ _ _ _ i k,← G.same _ _ _ _ j l,dist_self,dist_self,max_self] at h
    exact not_le_of_gt hδ h
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp
    (isClosedMap_fst_of_compactSpace _ closed).isOpen_compl _ good
  refine ⟨r,hr,?_⟩
  intro a b ha hb
  obtain ⟨c,d,m,k,l⟩ := G.exists_pair a b
  have near : (a,b) ∈ Metric.ball (x,z) r := by
    rw [Metric.mem_ball,dist_comm,Prod.dist_eq]
    exact max_lt ha hb
  have bound : max (dist y c) (dist w d) < δ := by
    apply lt_of_not_ge
    intro large
    exact h near ⟨((a,b),c,d,m),⟨k,l,large⟩,rfl⟩
  exact ⟨c,d,m,k,l,max_lt_iff.mp bound⟩

theorem unique_normal {x z n m : X} (ne : x ≠ z)
    (a : P.L x n = 0) (b : P.L z n = 0) (c : P.L x m = 0) (d : P.L z m = 0) :
    n = m := by
  have h : P.L x z < 1 := (P.range x z).2.lt_of_ne (fun e => ne ((P.unit _ _).mp e))
  have aux : ∀ u, P.L x u = 0 → P.L z u = 0 → ∃ t, P.pol x z 0 t = u ∧ cos t = 0 := by
    intro u i j
    obtain ⟨t,_,ht⟩ := P.cover x z u
    rw [i] at ht
    refine ⟨t,ht,?_⟩
    have hz := P.law x z _ _ 0 t (P.range x z) (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
    rw [P.start,ht,j] at hz
    have nz := (sqrt_pos.mpr (sub_pos.mpr h)).ne'
    simp [nz] at hz
    apply (mul_eq_zero.mp (show √(1-P.L x z) * cos t = 0 from ?_)).resolve_left nz
    nlinarith
  obtain ⟨s,hs,cs⟩ := aux n a b
  obtain ⟨t,ht,ct⟩ := aux m c d
  apply (P.unit _ _).mp
  rw [← hs,← ht,P.law _ _ _ _ _ _ (by simp) (by simp),cos_sub,cs,ct]
  have ss := sin_sq_add_cos_sq s
  have st := sin_sq_add_cos_sq t
  simp only [cs,ct,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at ss st
  simp [mul_pow,ss,st]

theorem plane_incidence (P : Plane X) : Incidence (Frame P.L) := by
  constructor
  · exact (isClosed_eq (P.cont.comp (continuous_fst.prodMk continuous_snd.fst))
      continuous_const).inter ((isClosed_eq (P.cont.comp
        (continuous_fst.prodMk continuous_snd.snd)) continuous_const).inter
        (isClosed_eq (P.cont.comp continuous_snd) continuous_const))
  · intro x y n i
    exact ⟨(P.symm _ _).trans i.1,i.2.2,i.2.1⟩
  · intro x y z n i j
    apply (P.unit _ _).mp
    have h := P.parseval j y
    rw [P.symm y x,i.1,i.2.2] at h
    linarith
  · intro a b
    obtain ⟨m,ha,hb⟩ := normal P a b
    obtain ⟨c,i⟩ := P.complete ha
    obtain ⟨d,j⟩ := P.complete hb
    exact ⟨c,d,m,⟨i.2.1,ha,(P.symm _ _).trans i.2.2⟩,
      ⟨j.2.1,hb,(P.symm _ _).trans j.2.2⟩⟩
  · intro x y z w n c d m i j ne k l
    exact unique_normal ne i.2.1 j.2.1 k.2.1 l.2.1

/-- Every pair belongs to a real slice, with the same squared overlap. -/
structure Slices (P : Plane X) (T : Y → Y → Y → Prop) where
  L : Y → Y → ℝ
  cont : Continuous (Function.uncurry L)
  unit : ∀ a b, L a b = 1 ↔ a = b
  through : ∀ a b, ∃ (ι : X → Y) (p q : X), ι p = a ∧ ι q = b ∧
    (∀ u v, L (ι u) (ι v) = P.L u v) ∧
    ∀ u v w, Frame P.L u v w → T (ι u) (ι v) (ι w)

def realSlices (P : Plane X) : Slices P (Frame P.L) :=
  ⟨P.L,P.cont,P.unit,fun a b => ⟨id,a,b,rfl,rfl,fun _ _ => rfl,fun _ _ _ i => i⟩⟩

theorem Slices.near [CompactSpace Y] (G : Slices P T) (x : Y) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ t : ℝ, 0 < t ∧ ∀ a b, dist x a < t → 1-G.L a b < ρ →
      dist x b < r := by
  let bad := {u : Y × Y | r ≤ dist x u.2}
  have hc : IsClosed bad := isClosed_le continuous_const (continuous_const.dist continuous_snd)
  let F := fun u : Y × Y => max (dist x u.1) (1-G.L u.1 u.2)
  have cf : Continuous F := (continuous_const.dist continuous_fst).max
    (continuous_const.sub G.cont)
  by_cases h : bad.Nonempty
  · obtain ⟨⟨a,b⟩,i,k⟩ := hc.isCompact.exists_isMinOn h cf.continuousOn
    have pos : 0 < F (a,b) := by
      by_contra! hn
      have eq : x = a := dist_le_zero.mp ((le_max_left _ _).trans hn)
      subst a
      have l : 1 ≤ G.L x b := by linarith [(le_max_right _ _).trans hn]
      obtain ⟨ι,p,q,hp,hq,j,_⟩ := G.through x b
      have u := (P.range p q).2
      rw [← j,hp,hq] at u
      have e := (G.unit x b).mp (le_antisymm u l)
      change r ≤ dist x b at i
      rw [e,dist_self] at i
      exact not_le_of_gt hr i
    refine ⟨_,pos,_,pos,?_⟩
    intro c d ha hb
    apply lt_of_not_ge
    intro hn
    exact not_le_of_gt (max_lt ha hb) (k (show (c,d) ∈ bad from hn))
  · exact ⟨1,one_pos,1,one_pos,fun a b _ _ => lt_of_not_ge (fun i => h ⟨(a,b),i⟩)⟩

theorem local_width [CompactSpace Y] (G : Slices P T) (hd : difference T f R)
    (hr : 0 ≤ R) (hb : ∀ y, |f y| ≤ B) (x : Y) : width f x ≤ 15*R := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let ξ := ε/16
  have pos : 0 < ξ := by unfold ξ; positivity
  obtain ⟨r,hr',h⟩ := near_upper hb (x := x) (lt_add_of_pos_right _ pos)
  obtain ⟨ρ,hρ,t,ht,k⟩ := G.near x hr'
  have hB := (abs_nonneg _).trans (hb x)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ξ/(B+1) by positivity) (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨s,hs,j⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const.sub G.cont) (continuous_const (y := scale ρ n)))
    (x,x) (by change 1-G.L x x < scale ρ n; rw [(G.unit _ _).mpr rfl,sub_self]; exact scale_pos hρ n)
  obtain ⟨a,ha,ua⟩ := approach f x (lt_min ht hs) pos
  obtain ⟨b,hb',ub⟩ := approach (-f) x hs pos
  obtain ⟨ι,p,q,hp,hq,l,i⟩ := G.through a b
  have sh : difference (Frame P.L) (f ∘ ι) R := fun _ _ _ _ _ u v =>
    hd _ _ _ _ _ (i _ _ _ u) (i _ _ _ v)
  have cap : ∀ z, 1-P.L p z < ρ → (f ∘ ι) z ≤ (f ∘ ι) p + 2*ξ := by
    intro z hz
    rw [Function.comp_apply,Function.comp_apply,hp]
    rw [← l,hp] at hz
    linarith [h _ (k a _ (lt_min_iff.mp ha).1 hz)]
  have small : 1-P.L p q < scale ρ n := by
    rw [← l,hp,hq]
    apply j (show (a,b) ∈ Metric.ball (x,x) s from ?_)
    rw [Metric.mem_ball,dist_comm,Prod.dist_eq]
    exact max_lt (lt_min_iff.mp ha).2 hb'
  have low := pole sh hr pos.le (fun z => hb (ι z)) hρ cap n q small
  rw [Function.comp_apply,Function.comp_apply,hp,hq] at low
  rw [Pi.neg_apply] at ub
  unfold width
  have tail := (lt_div_iff₀ (by positivity : 0 < B+1)).mp hn
  unfold ξ at *
  linarith [show 0 ≤ ((1:ℝ)/2)^n by positivity]

end EMG.SharedLine
