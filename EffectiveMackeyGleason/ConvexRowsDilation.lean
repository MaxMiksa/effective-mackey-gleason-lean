import EffectiveMackeyGleason.ConvexRows
import Mathlib.Analysis.Convex.Jensen

noncomputable section
namespace EMG.ConvexRows
variable {X Y D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  [Module ℝ D] [OrderedSMul ℝ D] {S : Spectrum X}

structure LiftFamily (S : Spectrum X) (good : X → Prop) (read : X →ₗ[ℝ] D)
    {k : ℕ} (f : Fin k → D) (q : Fin k → X) : Prop where
  member : ∀ i, good (q i)
  image : ∀ i, read (q i) = f i
  disjoint : ∀ i (t : Finset (Fin k)), i ∉ t → S.orth (q i) (∑ j ∈ t, q j)

/-- Dilation of a finite positive operator measure with an additional
subeffect of its total. Minimal lifts have no pure tail summand.
Tail transport fixes the compression and can align two minimal lifts. -/
structure Dilation (S : Spectrum X) (D : Type*) [AddCommGroup D] [PartialOrder D]
    [Module ℝ D] where
  read : X →ₗ[ℝ] D
  unit : D
  good : X → Prop
  proj : ∀ p, good p → S.proj p
  bounds : ∀ p, S.proj p → 0 ≤ read p ∧ read p ≤ unit
  lift : ∀ {k : ℕ} (f : Fin k → D), (∀ i, 0 ≤ f i) → ∑ i, f i ≤ unit →
    ∀ t, 0 ≤ t → t ≤ ∑ i, f i →
    ∃ q p r, LiftFamily S good read f q ∧ good p ∧ read p = t ∧
      S.proj r ∧ S.orth p r ∧ p+r = ∑ i, q i
  move : ∀ p q, good p → good q → read p = read q →
    ∃ U : X →ₗ[ℝ] X, U p = q ∧ (∀ x, good x → good (U x)) ∧
      (∀ x, S.proj x → S.proj (U x)) ∧ (∀ x, read (U x) = read x) ∧
      ∀ a b, S.orth a b → S.orth (U a) (U b)

/-- The compressed column effect is operator convex. Its source
compression is constant and its rectangular entry is the parameter. -/
structure Effects (H : Dilation S D) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  cell : Y → D
  convex : ConvexOn ℝ Set.univ cell
  positive : ∀ x, 0 ≤ cell x
  bounded : ∀ x, ‖x‖ ≤ 1 → cell x ≤ H.unit
  source : D →ₗ[ℝ] D
  constant : ∀ x, source (cell x) = source (cell 0)
  entry : D →ₗ[ℝ] Y
  linear : ∀ x, entry (cell x) = x
  null : X → Prop
  invisible : ∀ p, S.proj p → source (H.read p) = 0 → null p
  vertical : ∀ p (c : ℝ), H.good p → H.read p = c • cell 0 → null p
  flip : X → X
  reflect : ∀ p x, H.good p → H.read p = cell x →
    H.good (flip p) ∧ H.read (flip p) = cell (-x)
  separate : ∀ p, S.proj p → entry (H.read p) = 0 →
    ∃ a b, S.proj a ∧ S.proj b ∧ S.orth a b ∧ null a ∧ null b ∧ p = a+b
  opposite : ∀ p q, H.good p → H.good q → H.read p = H.read q →
    ∀ x (c : ℝ), 0 ≤ c → c ≤ 1 → ‖x‖ ≤ 1 → H.read p = c • cell x →
    ∃ r, S.proj r ∧ S.orth p r ∧ S.orth q r ∧ entry (H.read r) = -entry (H.read p)

variable {H : Dilation S D} {k : ℕ} {f : Fin k → D} {q : Fin k → X}

omit [IsOrderedAddMonoid D] [OrderedSMul ℝ D] in
theorem transport_family (a : LiftFamily S H.good H.read f q) (U : X →ₗ[ℝ] X)
    (g : ∀ x, H.good x → H.good (U x)) (e : ∀ x, H.read (U x) = H.read x)
    (o : ∀ x y, S.orth x y → S.orth (U x) (U y)) :
    LiftFamily S H.good H.read f (fun i => U (q i)) := by
  refine ⟨fun i => g _ (a.member i),fun i => (e _).trans (a.image i),?_⟩
  intro i t hi
  rw [← map_sum]
  exact o _ _ (a.disjoint i t hi)

omit [IsOrderedAddMonoid D] [OrderedSMul ℝ D] in
theorem prescribed_parent (H : Dilation S D) (f : Fin k → D) (pos : ∀ i, 0 ≤ f i)
    (cap : ∑ i, f i ≤ H.unit) {p : X} (hp : H.good p) (le : H.read p ≤ ∑ i, f i) :
    ∃ q r, LiftFamily S H.good H.read f q ∧ S.proj r ∧ S.orth p r ∧ p+r = ∑ i, q i := by
  obtain ⟨q,a,b,t,ha,ea,hb,o,j⟩ := H.lift f pos cap _ (H.bounds _ (H.proj _ hp)).1 le
  obtain ⟨U,u,g,v,e,w⟩ := H.move _ _ ha hp ea
  refine ⟨_,U b,transport_family (H:=H) t U g e w,v _ hb,u ▸ w _ _ o,?_⟩
  rw [← u,← map_add,j,map_sum]

omit [OrderedSMul ℝ D] in
theorem prescribed_child (H : Dilation S D) (f : Fin k → D) (pos : ∀ i, 0 ≤ f i)
    (cap : ∑ i, f i ≤ H.unit) {p : X} (hp : H.good p) (i : Fin k)
    (e : H.read p = f i) :
    ∃ q a b, LiftFamily S H.good H.read f q ∧ q i = p ∧ H.good a ∧
      H.read a = ∑ j, f j ∧ S.proj b ∧ S.orth a b ∧ a+b = ∑ j, q j := by
  have pos' : 0 ≤ ∑ j, f j := by
    exact Finset.sum_nonneg (fun j _ => pos j)
  obtain ⟨q,a,b,t,ha,ea,hb,o,j⟩ := H.lift f pos cap _ pos' le_rfl
  obtain ⟨U,u,g,v,r,w⟩ := H.move _ _ (t.member i) hp ((t.image i).trans e.symm)
  refine ⟨_,U a,U b,transport_family (H:=H) t U g r w,u,g _ ha,(r _).trans ea,v _ hb,w _ _ o,?_⟩
  rw [← map_add,j,map_sum]

omit [PartialOrder D] [IsOrderedAddMonoid D] [OrderedSMul ℝ D] in
theorem average_const (hk : 0 < k) (x : D) :
    ∑ _i : Fin k, (k:ℝ)⁻¹ • x = x := by
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    smul_inv_smul₀ h]

def scaled (E : Effects H Y) (f : Fin k → Y) (i : Fin k) := (k:ℝ)⁻¹ • E.cell (f i)

theorem avg_bounds (E : Effects H Y) (hk : 0 < k) (f : Fin k → Y) (h : ∀ i, ‖f i‖ ≤ 1) :
    (∀ i, 0 ≤ scaled E f i) ∧ (∑ i, scaled E f i ≤ H.unit) ∧
    E.cell ((k:ℝ)⁻¹ • ∑ i, f i) ≤ ∑ i, scaled E f i := by
  have pos : 0 ≤ (k:ℝ)⁻¹ := by positivity
  refine ⟨fun i => smul_nonneg pos (E.positive _),?_,?_⟩
  · exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      smul_le_smul_of_nonneg_left (E.bounded _ (h i)) pos)).trans (average_const hk H.unit).le
  · have sum : ∑ _i : Fin k, (k:ℝ)⁻¹ = 1 := by
      have nz : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      simp [nz]
    have t := E.convex.map_sum_le (fun _ _ => pos) sum (p:=f) (fun _ _ => Set.mem_univ _)
    rwa [← Finset.smul_sum] at t

omit [OrderedSMul ℝ D] in
theorem invisible_rest (E : Effects H Y) (hk : 0 < k) {f : Fin k → Y}
    (t : LiftFamily S H.good H.read (scaled E f) q)
    {a b : X} {x : Y} (h : H.read a = E.cell x)
    (hb : S.proj b) (e : a+b = ∑ i, q i) : E.null b := by
  apply E.invisible _ hb
  have z := congrArg E.source (congrArg H.read e)
  simp only [map_add,map_sum,h,t.image,scaled,map_smul,E.constant] at z
  rw [average_const hk] at z
  exact add_left_cancel (z.trans (add_zero _).symm)

def column (E : Effects H Y) (k : ℕ) (x : Y) (p : X) :=
  0 < k ∧ ‖x‖ ≤ 1 ∧ H.good p ∧ H.read p = (k:ℝ)⁻¹ • E.cell x

omit [IsOrderedAddMonoid D] [OrderedSMul ℝ D] in
theorem column_one (E : Effects H Y) {p : X} {x : Y} :
    column E 1 x p ↔ ‖x‖ ≤ 1 ∧ H.good p ∧ H.read p = E.cell x := by simp [column]

omit [IsOrderedAddMonoid D] [OrderedSMul ℝ D] in
theorem cancel_of_entry (E : Effects H Y) {p q : X} (u : S.proj p) (v : S.proj q)
    (o : S.orth p q) (e : E.entry (H.read q) = -E.entry (H.read p)) :
    Cancel S E.null p q := by
  refine ⟨u,v,o,E.separate _ (S.sum_proj u v o) ?_⟩
  rw [map_add,map_add,e,add_neg_cancel]

/-- Derive both changes of basis from a single effect dilation property.
In one direction the prescribed lift is a child; in the other it is
the parent. Jensen's inequality is precisely the subeffect test. -/
def chart (E : Effects H Y) : Chart S Y where
  null := E.null
  col := column E
  proj := fun h => H.proj _ h.2.2.1
  exists_col := by
    intro x hx
    have sum : ∑ _ : Fin 1, E.cell x = E.cell x := by simp
    obtain ⟨_,a,_,_,u,v,_⟩ := H.lift (fun _ : Fin 1 => E.cell x) (fun _ => E.positive _)
      (sum.le.trans (E.bounded _ hx)) _ (E.positive x) sum.ge
    exact ⟨a,(column_one E).mpr ⟨hx,u,v⟩⟩
  zero := fun h => E.vertical _ _ h.2.2.1 h.2.2.2
  flip := E.flip
  neg := by
    intro x p hp
    obtain ⟨hx,g,e⟩ := (column_one E).mp hp
    exact (column_one E).mpr ⟨by simpa using hx,E.reflect _ _ g e⟩
  common := by
    intro k x p q hp hq
    obtain ⟨hk,hx,a,u⟩ := hp
    obtain ⟨_,_,b,v⟩ := hq
    have le : (k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
    obtain ⟨r,hr,o,w,t⟩ := E.opposite _ _ a b (u.trans v.symm) x _ (by positivity) le hx u
    exact ⟨r,cancel_of_entry E (H.proj _ a) hr o t,
      cancel_of_entry E (H.proj _ b) hr w (by rw [v,← u]; exact t)⟩
  repeat_col := by
    intro k hk x p hp
    obtain ⟨h,hx,g,e⟩ := hp
    let f := fun _ : Fin k => x
    obtain ⟨pos,cap,_⟩ := avg_bounds E h f (fun _ => hx)
    let i : Fin k := ⟨0,h⟩
    obtain ⟨q,a,b,t,u,v,w,s,o,j⟩ := prescribed_child H _ pos cap g i e
    have z : H.read a = E.cell x := w.trans (average_const h (E.cell x))
    exact ⟨a,q,(column_one E).mpr ⟨hx,v,z⟩,
      ⟨H.proj _ v,fun l => H.proj _ (t.member l),t.disjoint,
        b,s,invisible_rest E h t z s j,o,j⟩,
      ⟨i,u⟩,fun l => ⟨h,hx,t.member l,t.image l⟩⟩
  rotate := by
    intro k hk f hf p hp
    obtain ⟨_,g,e⟩ := (column_one E).mp hp
    have h : 0 < k := by omega
    obtain ⟨pos,cap,sub⟩ := avg_bounds E h f hf
    obtain ⟨q,b,t,s,o,j⟩ := prescribed_parent H _ pos cap g (e.le.trans sub)
    exact ⟨q,⟨H.proj _ g,fun l => H.proj _ (t.member l),t.disjoint,
      b,s,invisible_rest E h t e s j,o,j⟩,
      fun l => ⟨h,hf l,t.member l,t.image l⟩⟩

end EMG.ConvexRows
