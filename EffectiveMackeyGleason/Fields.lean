import EffectiveMackeyGleason.Pair

noncomputable section
namespace EMG.Fields
open Constants

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Spectrum W} {A : Spectrum Y} {f : W → ℝ} {B G ε : ℝ}

def residual (f : W → ℝ) (φ : W →L[ℝ] ℝ) (p : W) := f p - φ p

theorem subtract_data (d : Data S f B ε) {φ : W →L[ℝ] ℝ} {r : ℝ}
    (h : NearOn S.proj f φ r) : Data S (residual f φ) r ε := by
  refine ⟨(abs_nonneg _).trans (h 0 S.zero), d.error_nonneg,
    by simp [residual, d.zero], h, ?_⟩
  intro p q hp hq ho
  convert d.add p q hp hq ho using 2
  simp only [defect, residual, map_add]
  ring

theorem cut_error (d : Data S f B ε) (φ : W →L[ℝ] ℝ) {l : List W}
    (c : Cut S l) {v : ℝ} (h : ∀ p ∈ l, |f p - φ p| ≤ v) :
    |f l.sum - φ l.sum| ≤ (l.length - 1 : ℝ)*ε + l.length*v := by
  have e : |(l.map f).sum - φ l.sum| ≤ l.length*v := by
    clear c
    induction l with
    | nil => simp
    | cons p l ih =>
      have a := abs_le.mp (h p (by simp))
      have b := abs_le.mp (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      simp only [List.map_cons, List.sum_cons, map_add, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (reassemble d c).2 e)

/-- The Boolean approximation principle on the base, without a norm hypothesis
on the output. Its norm will be derived from the spectral expansion. -/
def BooleanFit (A : Spectrum Y) : Prop :=
  ∀ (g : Y → ℝ) (b e : ℝ), Data A g b e → ∃ ν, Fits A g ν (K*e)

structure Coordinates (S : Spectrum W) (A : Spectrum Y) where
  axis : Fin 9 → Y →ₗ[ℝ] W
  coord : Fin 9 → W →L[ℝ] Y
  proj : ∀ i s, A.proj s → S.proj (axis i s)
  orth : ∀ i s t, A.proj s → A.proj t → A.orth s t → S.orth (axis i s) (axis i t)
  dual : ∀ i j s, coord i (axis j s) = if i = j then s else 0
  budget : ∑ i, ‖coord i‖ ≤ 12 + 3 * (1 + 2 * Real.sqrt 2)

variable (C : Coordinates S A)

theorem axis_data (d : Data S f B ε) (i : Fin 9) :
    Data A (f ∘ C.axis i) B ε := by
  refine ⟨d.bound_nonneg, d.error_nonneg, by simp [d.zero],
    fun s hs => d.bound _ (C.proj i s hs), ?_⟩
  intro s t hs ht ho
  simpa [defect] using d.add _ _ (C.proj i s hs) (C.proj i t ht) (C.orth i s t hs ht ho)

def correction (ν : Fin 9 → Y →L[ℝ] ℝ) : W →L[ℝ] ℝ :=
  ∑ i, (ν i).comp (C.coord i)

theorem correction_axis (ν : Fin 9 → Y →L[ℝ] ℝ) (j : Fin 9) (s : Y) :
    correction C ν (C.axis j s) = ν j s := by
  simp [correction, ContinuousLinearMap.sum_apply, C.dual, apply_ite]

structure Corrects (C : Coordinates S A) (f : W → ℝ) (B ε : ℝ)
    (φ : W →L[ℝ] ℝ) : Prop where
  axis : ∀ i s, A.proj s → |f (C.axis i s) - φ (C.axis i s)| ≤ K*ε
  norm : ‖φ‖ ≤ Cnorm*(B+ε)

theorem common_correction (d : Data S f B ε) (hb : BooleanFit A) :
    ∃ φ, Corrects C f B ε φ := by
  choose ν hν using fun i => hb _ _ _ (axis_data C d i)
  refine ⟨correction C ν, ?_, ?_⟩
  · intro i s hs
    rw [correction_axis]
    exact hν i s hs
  · have he := d.error_nonneg
    have hn : 0 ≤ K*ε := by unfold K; positivity
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ i, ‖C.coord i‖ * (2*(B+K*ε)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_comm]
        exact ((ν i).opNorm_comp_le (C.coord i)).trans
          (mul_le_mul_of_nonneg_right (fit_norm (axis_data C d i) hn (hν i)) (norm_nonneg _))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right C.budget
          (mul_nonneg (by norm_num) (add_nonneg d.bound_nonneg hn))).trans
          (coordinate_norm d.bound_nonneg he)

/-- Pointwise compactness suffices even on a nonseparable block. -/
def candidates (S : Spectrum W) (f : W → ℝ) (B : ℝ) : Set (ℝ × (W → ℝ)) :=
  (Set.Icc 0 B ×ˢ {g | ∀ x : W, g x ∈ Set.Icc (-(4*B*‖x‖)) (4*B*‖x‖)}) ∩
  ({z | ∀ x y, z.2 (x+y) = z.2 x + z.2 y} ∩
   {z | ∀ (t : ℝ) x, z.2 (t • x) = t * z.2 x} ∩
   {z | ∀ p, S.proj p → |f p - z.2 p| ≤ z.1})

theorem compact_candidates : IsCompact (candidates S f B) := by
  apply (isCompact_Icc.prod (isCompact_pi_infinite (fun _ => isCompact_Icc))).inter_right
  simp only [Set.setOf_forall]
  have ev (x : W) : Continuous (fun z : ℝ × (W → ℝ) => z.2 x) :=
    (continuous_apply x).comp continuous_snd
  exact ((isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (ev _) ((ev x).add (ev y))).inter
    (isClosed_iInter fun t => isClosed_iInter fun x =>
      isClosed_eq (ev _) (continuous_const.mul (ev x)))).inter
    (isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.sub (ev p)).abs continuous_fst)

theorem candidate_of_fit (d : Data S f B ε) {φ : W →L[ℝ] ℝ} {r : ℝ}
    (h : NearOn S.proj f φ r) (hr : r ≤ B) :
    (r, ⇑φ) ∈ candidates S f B := by
  have h0 := (abs_nonneg _).trans (h 0 S.zero)
  refine ⟨⟨⟨h0,hr⟩, ?_⟩, ⟨fun x y => map_add φ x y, fun t x => map_smul φ t x⟩, h⟩
  intro x
  have hn : ‖φ‖ ≤ 4*B := (fit_norm d h0 h).trans (by linarith)
  have hx := (φ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg x))
  rw [Real.norm_eq_abs] at hx
  exact abs_le.mp hx

theorem best_exists (d : Data S f B ε) :
    ∃ (φ : W →L[ℝ] ℝ) (r : ℝ), NearOn S.proj f φ r ∧
      ∀ ψ t, NearOn S.proj f ψ t → r ≤ t := by
  have h : NearOn S.proj f 0 B := by
    intro p hp
    simpa using d.bound p hp
  obtain ⟨⟨r,g⟩, hz, hm⟩ := compact_candidates.exists_isMinOn
    ⟨_,candidate_of_fit d h le_rfl⟩ continuous_fst.continuousOn
  let L : W →ₗ[ℝ] ℝ := { toFun := g, map_add' := hz.2.1.1, map_smul' := hz.2.1.2 }
  have b (x : W) : ‖L x‖ ≤ 4*B*‖x‖ := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (hz.1.2 x)
  refine ⟨L.mkContinuous _ b,r,hz.2.2,?_⟩
  intro ψ t ht
  rcases le_total t B with hle | hle
  · exact hm (candidate_of_fit d ht hle)
  · exact hz.1.1.2.trans hle

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Scalar self-adjoint model. A frame is an ordered orthogonal basis of rays. -/
structure Model (T : Type*) [AddCommGroup T] [Module ℝ T] where
  ray : T → Prop
  frame : T → T → T → Prop
  unit : T
  tr : T →ₗ[ℝ] ℝ
  trace_one : ∀ x, ray x → tr x = 1
  basis : ∀ x y z, frame x y z → ray x ∧ ray y ∧ ray z ∧ x + y + z = unit
  refRay : Fin 9 → T
  ref_mem : ∀ i, ray (refRay i)
  expand : ∀ x, ray x → ∃ (w : Fin 9 → ℝ) (a b c : ℝ),
    x = ∑ i, w i • refRay i ∧ a^2+b^2+c^2 = 1 ∧
    ∑ i, |w i| ≤ 1 + 4*Real.sqrt 2*(a*b+a*c+b*c)

variable {M : Model T}

/-- The centered scalar three-dimensional theorem is an external input. -/
def ScalarFit (M : Model T) (G : ℝ) : Prop :=
  ∀ (g : T → ℝ) (b e : ℝ), 0 ≤ e → (∀ x, M.ray x → |g x| ≤ b) →
    (∀ x y z, M.frame x y z → |g x + g y + g z| ≤ e) →
    ∃ q : T →ₗ[ℝ] ℝ, ∀ x, M.ray x → |g x - q x| ≤ G*e

structure Copy (S : Spectrum W) (M : Model T) where
  incl : T →ₗ[ℝ] W
  proj : ∀ x, M.ray x → S.proj (incl x)
  frames : ∀ x y z, M.frame x y z → Cut S [incl x, incl y, incl z]

/-- The fit is needed only on the centered copies of this particular datum. -/
def SliceFit (S : Spectrum W) (M : Model T) (f : W → ℝ) (G : ℝ) : Prop :=
  ∀ (L : Copy S M) (u b e : ℝ), 0 ≤ e →
    let g := fun x => f (L.incl x) - u
    (∀ x, M.ray x → |g x| ≤ b) →
    (∀ x y z, M.frame x y z → |g x + g y + g z| ≤ e) →
    ∃ q : T →ₗ[ℝ] ℝ, ∀ x, M.ray x → |g x - q x| ≤ G*e

def ResidualFit (S : Spectrum W) (M : Model T) (f : W → ℝ) (G : ℝ) :=
  ∀ ψ : W →L[ℝ] ℝ, SliceFit S M (residual f ψ) G

theorem unrestricted_slices (h : ScalarFit M G) : ResidualFit S M f G := by
  intro ψ L u b e he
  exact h _ b e he

/-- In the measurable case regularity is required only on the indicated copies.
No regularity is demanded of an arbitrary bounded function on the ray space. -/
theorem restricted_slices (allowed : (T → ℝ) → Prop)
    (reg : ∀ (L : Copy S M) (ψ : W →L[ℝ] ℝ) (u : ℝ),
      allowed (fun x => f (L.incl x) - ψ (L.incl x) - u))
    (h : ∀ (g : T → ℝ) (b e : ℝ), allowed g → 0 ≤ e →
      (∀ x, M.ray x → |g x| ≤ b) →
      (∀ x y z, M.frame x y z → |g x + g y + g z| ≤ e) →
      ∃ q : T →ₗ[ℝ] ℝ, ∀ x, M.ray x → |g x - q x| ≤ G*e) :
    ResidualFit S M f G := by
  intro ψ L u b e he
  exact h _ b e (reg L ψ u) he

theorem frame_defect (d : Data S f B ε) (L : Copy S M) {x y z : T}
    (h : M.frame x y z) :
    |f (L.incl x) + f (L.incl y) + f (L.incl z) - f (L.incl M.unit)| ≤ 2*ε := by
  have a := (reassemble d (L.frames x y z h)).2
  simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, add_zero,
    List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    ← add_assoc, ← map_add, (M.basis x y z h).2.2.2] at a
  rw [abs_sub_comm]
  convert a using 2
  ring

theorem copy_fit (d : Data S f B ε) (hs : SliceFit S M f G) (L : Copy S M) :
    ∃ q : T →ₗ[ℝ] ℝ, ∀ x, M.ray x → |f (L.incl x) - q x| ≤ 2*G*ε := by
  let u := f (L.incl M.unit) / 3
  let g := fun x => f (L.incl x) - u
  have hb (x) (hx : M.ray x) : |g x| ≤ B + |u| :=
    (abs_sub _ _).trans (add_le_add (d.bound _ (L.proj x hx)) le_rfl)
  have hf (x y z) (h : M.frame x y z) : |g x + g y + g z| ≤ 2*ε := by
    unfold g u
    convert frame_defect d L h using 2
    ring
  obtain ⟨q,hq⟩ := hs L u _ _ (mul_nonneg (by norm_num) d.error_nonneg) hb hf
  refine ⟨q + u • M.tr, ?_⟩
  intro x hx
  simp only [LinearMap.add_apply, LinearMap.smul_apply, M.trace_one x hx, smul_eq_mul, mul_one]
  rw [← sub_sub, sub_right_comm, mul_comm (2 : ℝ) G, mul_assoc]
  exact hq x hx

/-- A pair in one rotated copy, with its two nonzero spectral values encoded
by a scaled difference of rays. No regularity of f is required. -/
def Leg (S : Spectrum W) (M : Model T) (p z : W) (η : ℝ) : Prop :=
  ∃ (L : Copy S M) (x y u v : T), M.ray x ∧ M.ray y ∧ M.ray u ∧ M.ray v ∧
    L.incl x = p ∧ L.incl y = z ∧ x-y = η • (u-v)

theorem leg_estimate (d : Data S f B ε) (hs : SliceFit S M f G)
    {p z : W} {η : ℝ} (he : 0 ≤ η) (h : Leg S M p z η) :
    |f p - f z| ≤ (B+2*G*ε)*(2*η) + 4*G*ε := by
  obtain ⟨L,x,y,u,v,hx,hy,hu,hv,rfl,rfl,hxy⟩ := h
  obtain ⟨q,hq⟩ := copy_fit d hs L
  have bound (t) (ht : M.ray t) : |q t| ≤ B+2*G*ε := by
    have a := abs_le.mp (hq t ht)
    have b := abs_le.mp (d.bound _ (L.proj t ht))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have a : |q x - q y| ≤ (B+2*G*ε)*(2*η) := by
    rw [← map_sub, hxy, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg he, map_sub]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (bound u hu) (bound v hv))) he).trans (le_of_eq (by ring))
  have b := abs_le.mp (hq x hx)
  have c := abs_le.mp (hq y hy)
  have e := abs_le.mp a
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem two_leg_estimate (d : Data S f B ε) (hs : SliceFit S M f G)
    {p q z : W} {η : ℝ} (he : 0 ≤ η) (a : Leg S M p z η) (b : Leg S M q z η) :
    |f p - f q| ≤ 4*(B+2*G*ε)*η + 8*G*ε := by
  have x := abs_le.mp (leg_estimate d hs he a)
  have y := abs_le.mp (leg_estimate d hs he b)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A constant ray on a clopen set. -/
def ProductRay (C : Coordinates S A) (M : Model T) (p : W) : Prop :=
  ∃ (s : Y) (L : Copy S M) (x : T), A.proj s ∧ M.ray x ∧ L.incl x = p ∧
    ∀ i, L.incl (M.refRay i) = C.axis i s

variable {C} {φ : W →L[ℝ] ℝ}

theorem product_estimate (d : Data S f B ε) (hs : SliceFit S M f G) (hg : 0 ≤ G)
    (hc : Corrects C f B ε φ) {p : W} (h : ProductRay C M p) :
    |f p - φ p| ≤ Cprod G * ε := by
  obtain ⟨s,L,x,hs',hx,rfl,ha⟩ := h
  obtain ⟨q,hq⟩ := copy_fit d hs L
  obtain ⟨w,a,b,c,hw,hn,hl⟩ := M.expand x hx
  have ex (l : T →ₗ[ℝ] ℝ) : l x = ∑ i, w i * l (M.refRay i) := by
    rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul]
  have e := ex (φ.toLinearMap.comp L.incl)
  change φ (L.incl x) = ∑ i, w i * φ (L.incl (M.refRay i)) at e
  rw [e]
  refine product_block hg d.error_nonneg w (fun i => q (M.refRay i))
    (fun i => φ (L.incl (M.refRay i))) (hl.trans (rank_one_sum hn).le) ?_ ?_
  · rw [← ex q]
    exact hq x hx
  · intro i
    have t := hq _ (M.ref_mem i)
    dsimp only
    rw [ha] at t ⊢
    exact (abs_sub_le _ _ _).trans (add_le_add (by rw [abs_sub_comm]; exact t) (hc.axis i s hs'))

def cells : ℕ := 3 * gridCount fixedNet ^ 4

/-- A clopen unit, allowing the empty support. -/
def UnitPiece (C : Coordinates S A) (p : W) : Prop :=
  ∃ s, A.proj s ∧ Cut S [C.axis 0 s, C.axis 1 s, C.axis 2 s] ∧
    [C.axis 0 s, C.axis 1 s, C.axis 2 s].sum = p

/-- Geometry only. The grid uses the four-coordinate diameter before
normalization; the two legs need only exist for distinct nearby fields.
Rank one includes fields on an empty clopen piece. -/
structure Geometry (C : Coordinates S A) (M : Model T) where
  one : W → Prop
  grid : ∀ p, one p → ∃ l : List W, Cut S l ∧ l.length ≤ cells ∧
    (∀ x ∈ l, ProductRay C M x) ∧ one l.sum ∧
    ‖p - l.sum‖ ≤ 2 * (2 * (2 / (gridCount fixedNet : ℝ)))
  bridge : ∀ p q, one p → one q → p ≠ q → ‖p-q‖ < 1 →
    ∃ z, Leg S M p z ‖p-q‖ ∧ Leg S M q z ‖p-q‖
  strata : ∀ p, S.proj p → ∃ a b c t, Cut S [a,b,c] ∧ [a,b,c].sum = p ∧
    one a ∧ one t ∧ Cut S [b,t] ∧ UnitPiece C (b+t) ∧ UnitPiece C c

theorem grid_products (d : Data S f B ε) (hs : SliceFit S M f G) (hg : 0 ≤ G)
    (hc : Corrects C f B ε φ) {l : List W} (hl : Cut S l) (hn : l.length ≤ cells)
    (hp : ∀ x ∈ l, ProductRay C M x) :
    |f l.sum - φ l.sum| ≤ (cells : ℝ)*(Cprod G+1)*ε := by
  have e := cut_error d φ hl (fun x hx => product_estimate d hs hg hc (hp x hx))
  have he := d.error_nonneg
  have ht : (l.length : ℝ) ≤ cells := by exact_mod_cast hn
  have hpos : 0 ≤ (Cprod G+1)*ε := by unfold Cprod K; positivity
  exact e.trans (by linarith [mul_le_mul_of_nonneg_right ht hpos])

theorem ray_modulus (d : Data S f B ε) (hs : SliceFit S M f G) (hg : 0 ≤ G)
    (H : Geometry C M) {p q : W} (hp : H.one p) (hq : H.one q) (hr : ‖p-q‖ < fixedNet) :
    |f p - f q| ≤ 4*(B+2*G*ε)*fixedNet + 8*G*ε := by
  have he := d.error_nonneg
  have hb := d.bound_nonneg
  have hd := fixedNet_range.1
  by_cases h : p = q
  · rw [h, sub_self, abs_zero]
    positivity
  obtain ⟨z,a,b⟩ := H.bridge p q hp hq h
    (hr.trans (fixedNet_range.2.trans δ₀_bounds.2))
  exact (two_leg_estimate d hs (norm_nonneg _) a b).trans
    (add_le_add (mul_le_mul_of_nonneg_left hr.le (by positivity)) le_rfl)

theorem rank_one_estimate (d : Data S f B ε) (hs : SliceFit S M f G) (hg : 0 ≤ G)
    (hc : Corrects C f B ε φ) (H : Geometry C M) {p : W} (hp : H.one p) :
    |f p - φ p| ≤ E₁ G B ε fixedNet cells := by
  obtain ⟨l,hl,hn,hx,hq,hr⟩ := H.grid p hp
  have ht := grid_strict fixedNet_range.1 hr
  have a := ray_modulus d hs hg H hp hq ht
  have b := grid_products d hs hg hc hl hn hx
  have c := (φ.le_opNorm (p-l.sum)).trans (mul_le_mul hc.norm ht.le
    (norm_nonneg _) ((norm_nonneg _).trans hc.norm))
  rw [map_sub, Real.norm_eq_abs, abs_sub_comm] at c
  exact (abs_sub_le _ (φ l.sum) _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add a b)) c)

theorem unit_estimate (d : Data S f B ε) (hc : Corrects C f B ε φ)
    {p : W} (h : UnitPiece C p) : |f p - φ p| ≤ (2+3*K)*ε := by
  obtain ⟨s,hs,hl,rfl⟩ := h
  have e := cut_error d φ hl (v := K*ε) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hc.axis _ s hs)
  simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at e
  linarith

theorem rank_two_estimate (d : Data S f B ε) (hs : SliceFit S M f G) (hg : 0 ≤ G)
    (hc : Corrects C f B ε φ) (H : Geometry C M) {p t : W} (ht : H.one t)
    (hl : Cut S [p,t]) (hu : UnitPiece C (p+t)) :
    |f p - φ p| ≤ E₁ G B ε fixedNet cells + (3+3*K)*ε := by
  have e := (reassemble d hl).2
  simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, add_zero,
    List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at e
  have a := unit_estimate d hc hu
  rw [map_add] at a
  have b := rank_one_estimate d hs hg hc H ht
  rw [abs_le] at e a b ⊢
  constructor <;> linarith

theorem field_estimate (d : Data S f B ε) (hs : SliceFit S M f G) (hg : 0 ≤ G)
    (hc : Corrects C f B ε φ) (H : Geometry C M) :
    NearOn S.proj f φ (2 * E₁ G B ε fixedNet cells + (7+6*K)*ε) := by
  intro p hp
  obtain ⟨a,b,c,t,hl,rfl,ha,ht,hbt,hu,hc'⟩ := H.strata p hp
  have e := (reassemble d hl).2
  have x := rank_one_estimate d hs hg hc H ha
  have y := rank_two_estimate d hs hg hc H ht hbt hu
  have z := unit_estimate d hc hc'
  simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, add_zero, map_add,
    List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at e ⊢
  rw [abs_le] at e x y z ⊢
  constructor <;> linarith

/-- Direct construction of the input consumed by EMG.net_fit. -/
def toNetInput (d : Data S f B ε) (hb : BooleanFit A) (hs : ResidualFit S M f G)
    (hg : 0 ≤ G) (H : Geometry C M) : NetInput S.proj f G ε := by
  let ψ := (best_exists d).choose
  have hψ := (best_exists d).choose_spec
  let r := hψ.choose
  have hit : NearOn S.proj f ψ r := hψ.choose_spec.1
  have dr := subtract_data d hit
  have hφ := common_correction C dr hb
  exact ⟨ψ,r,hit,hψ.choose_spec.2,cells,grid_card fixedNet_range.1 fixedNet_range.2.le,
    hφ.choose,field_estimate dr (hs ψ) hg hφ.choose_spec H⟩

theorem net_input (d : Data S f B ε) (hb : BooleanFit A) (hs : ResidualFit S M f G)
    (hg : 0 ≤ G) (H : Geometry C M) : Nonempty (NetInput S.proj f G ε) :=
  ⟨toNetInput d hb hs hg H⟩

theorem field_fit (d : Data S f B ε) (hb : BooleanFit A) (hs : ResidualFit S M f G)
    (hg : 0 ≤ G) (H : Geometry C M) : ∃ ψ, Fits S f ψ (boot G * ε) :=
  ⟨_, net_fit (toNetInput d hb hs hg H) hg d.error_nonneg⟩

/-- Only finite additivity is requested of the Boolean correction. -/
def BooleanCharge (A : Spectrum Y) : Prop :=
  ∀ (g : Y → ℝ) (b e : ℝ), Data A g b e → ∃ ν : Y → ℝ, ν 0 = 0 ∧
    (∀ p q, A.proj p → A.proj q → A.orth p q → ν (p+q) = ν p + ν q) ∧
    ∀ p, A.proj p → |g p - ν p| ≤ K*e

/-- Finite clopen refinement. Evaluate at one point in each nonempty atom.
The empty union is included in the orthogonality condition. -/
def Refinable (A : Spectrum Y) : Prop :=
  ∀ u : Finset {p // A.proj p}, ∃ (s : Finset Y) (ev : Y → Y →L[ℝ] ℝ),
    (∀ a ∈ s, A.proj a ∧ ‖ev a‖ ≤ 1) ∧
    (∀ a ∈ s, ∀ t : Finset Y, t ⊆ s → a ∉ t → A.orth a (∑ x ∈ t, x)) ∧
    ∀ p ∈ u, ∃ t : Finset Y, t ⊆ s ∧ (∑ a ∈ t, a) = p.val ∧
      ∀ a ∈ s, (a ∈ t → ev a p.val = 1) ∧ (a ∉ t → ev a p.val = 0)

variable {ν : Y → ℝ} {v : ℝ}

theorem charge_sum (d : Data A ν v 0) {s : Finset Y}
    (hp : ∀ a ∈ s, A.proj a)
    (ho : ∀ a ∈ s, ∀ t : Finset Y, t ⊆ s → a ∉ t → A.orth a (∑ x ∈ t, x))
    (t : Finset Y) (ht : t ⊆ s) :
    A.proj (∑ a ∈ t, a) ∧ ν (∑ a ∈ t, a) = ∑ a ∈ t, ν a := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [A.zero, d.zero]
  | @insert a t ha ih =>
    obtain ⟨ha',ht'⟩ := Finset.insert_subset_iff.mp ht
    obtain ⟨h1,h2⟩ := ih ht'
    have h := ho a ha' t ht' ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨A.sum_proj (hp a ha') h1 h, ?_⟩
    have e := abs_le.mp (d.add _ _ (hp a ha') h1 h)
    unfold defect at e
    linarith

theorem charge_variation (d : Data A ν v 0) {s : Finset Y}
    (hp : ∀ a ∈ s, A.proj a)
    (ho : ∀ a ∈ s, ∀ t : Finset Y, t ⊆ s → a ∉ t → A.orth a (∑ x ∈ t, x)) :
    ∑ a ∈ s, |ν a| ≤ 2*v := by
  classical
  have b (t : Finset Y) (ht : t ⊆ s) : |∑ a ∈ t, ν a| ≤ v := by
    obtain ⟨h1,h2⟩ := charge_sum d hp ho t ht
    rw [← h2]
    exact d.bound _ h1
  let P := fun a => 0 ≤ ν a
  rw [← Finset.sum_filter_add_sum_filter_not s P]
  have x : ∑ a ∈ s.filter P, |ν a| = ∑ a ∈ s.filter P, ν a :=
    Finset.sum_congr rfl (fun _ h => abs_of_nonneg (Finset.mem_filter.mp h).2)
  have y : ∑ a ∈ s.filter (fun a => ¬ P a), |ν a| =
      -(∑ a ∈ s.filter (fun a => ¬ P a), ν a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun _ h =>
      abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp h).2))
  rw [x,y]
  linarith [(abs_le.mp (b _ (Finset.filter_subset P s))).2,
    (abs_le.mp (b _ (Finset.filter_subset (fun a => ¬ P a) s))).1]

theorem finite_charge_fit (d : Data A ν v 0) (hr : Refinable A)
    (u : Finset {p // A.proj p}) :
    ∃ L : Y →L[ℝ] ℝ, ‖L‖ ≤ 2*v ∧ ∀ p ∈ u, L p.val = ν p.val := by
  classical
  obtain ⟨s,ev,ha,ho,hp⟩ := hr u
  refine ⟨∑ a ∈ s, ν a • ev a, ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (charge_variation d (fun a h => (ha a h).1) ho))
    intro a h
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro x
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact ((ev a).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (ha a h).2)
  · intro p h
    obtain ⟨t,ht,he,hx⟩ := hp p h
    have e := (charge_sum d (fun a h => (ha a h).1) ho t ht).2
    rw [he] at e
    rw [e, ContinuousLinearMap.sum_apply]
    refine (Finset.sum_subset ht ?_).symm.trans (Finset.sum_congr rfl ?_)
    · intro a h1 h2
      simp [(hx a h1).2 h2]
    · intro a h1
      simp [(hx a (ht h1)).1 h1]

/-- Compactness glues the finite point-evaluation formulas. No choice of
compatible sample points across refinements is needed. -/
theorem extend_charge (d : Data A ν v 0) (hr : Refinable A) :
    ∃ L : Y →L[ℝ] ℝ, ∀ p, A.proj p → L p = ν p := by
  let sets := fun p : {p // A.proj p} => {z : ℝ × (Y → ℝ) | z.2 p.val = ν p.val}
  have closed (p) : IsClosed (sets p) :=
    isClosed_eq ((continuous_apply p.val).comp continuous_snd) continuous_const
  have compact : IsCompact (candidates A (fun _ => 0) (2*v)) := compact_candidates
  have finite (u : Finset {p // A.proj p}) :
      (candidates A (fun _ => 0) (2*v) ∩ ⋂ p ∈ u, sets p).Nonempty := by
    obtain ⟨L,hn,hL⟩ := finite_charge_fit d hr u
    have hv := d.bound_nonneg
    have dz : Data A (fun _ => 0) (2*v) 0 :=
      ⟨by positivity,le_rfl,rfl,by intros; simp; positivity,by intros; simp [defect]⟩
    refine ⟨(2*v,⇑L), candidate_of_fit dz (φ := L) ?_ le_rfl,
      Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun hp => hL p hp⟩
    intro p hp
    rw [zero_sub, abs_neg, ← Real.norm_eq_abs]
    exact (L.le_opNorm p).trans ((mul_le_of_le_one_right (norm_nonneg _) (A.unit hp)).trans hn)
  obtain ⟨⟨r,g⟩,hz,he⟩ := compact.inter_iInter_nonempty sets closed finite
  let L : Y →ₗ[ℝ] ℝ := { toFun := g, map_add' := hz.2.1.1, map_smul' := hz.2.1.2 }
  have b (x : Y) : ‖L x‖ ≤ 4*(2*v)*‖x‖ := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (hz.1.2 x)
  exact ⟨L.mkContinuous _ b, fun p hp => Set.mem_iInter.mp he ⟨p,hp⟩⟩

theorem boolean_fit (hr : Refinable A) (hb : BooleanCharge A) : BooleanFit A := by
  intro g b e d
  obtain ⟨ν,hz,ha,hf⟩ := hb g b e d
  have hn := d.bound_nonneg
  have he := d.error_nonneg
  have dn : Data A ν (b+K*e) 0 := by
    refine ⟨by unfold K; positivity,le_rfl,hz,?_,?_⟩
    · intro p hp
      have a := abs_le.mp (hf p hp)
      have c := abs_le.mp (d.bound p hp)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro p q hp hq ho
      simp [defect,ha p q hp hq ho]
  obtain ⟨L,hL⟩ := extend_charge dn hr
  refine ⟨L,fun p hp => ?_⟩
  rw [hL p hp]
  exact hf p hp

theorem net_input_of_charge (d : Data S f B ε) (hr : Refinable A) (hb : BooleanCharge A)
    (hs : ResidualFit S M f G) (hg : 0 ≤ G) (H : Geometry C M) :
    Nonempty (NetInput S.proj f G ε) :=
  net_input d (boolean_fit hr hb) hs hg H

end EMG.Fields
