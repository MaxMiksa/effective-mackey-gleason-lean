import EffectiveMackeyGleason.Main

noncomputable section
namespace EMG.Flow

open Finset

variable {X : Type*} [NormedAddCommGroup X]

abbrev Dart (n : ℕ) := Fin n × Fin 32

/-- Each pair of opposite slots is one edge. The other endpoint of a dart
is the first coordinate of its reverse. Parallel edges need no special case. -/
structure Graph (n : ℕ) where
  rev : Equiv.Perm (Dart n)
  twice : Function.Involutive rev
  free : ∀ e, rev e ≠ e

def Supports {n : ℕ} (G : Graph n) (X : Type*) [NormedAddCommGroup X] (b : ℝ) : Prop :=
  ∀ x : Fin n → X, (∑ v, x v) = 0 → (∀ v, ‖x v‖ ≤ 1) →
    ∃ J : Dart n → X, (∀ e, J (G.rev e) = -J e) ∧
      (∀ v, ∑ i, J (v,i) = x v) ∧ ∀ e, ‖J e‖ ≤ b

/-- The graph can depend on the tolerance and size threshold, not on the load. -/
def Family (X : Type*) [NormedAddCommGroup X] (d : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ G : Graph n, Supports G X (d + δ)

theorem edge_cancel {n : ℕ} (G : Graph n) (J : Dart n → X)
    (h : ∀ e, J (G.rev e) = -J e) (f : X → ℝ) (hf : ∀ x, f (-x) = -f x) :
    (∑ e, f (J e)) = 0 := by
  have eq := Equiv.sum_comp G.rev (fun e => f (J e))
  simp only [h, hf, sum_neg_distrib] at eq
  linarith

def width : ℕ → ℕ
  | 0 => 1
  | m+1 => width m + width m

def pack : (m : ℕ) → (Fin (width m) → X) → Row X m
  | 0, x => .leaf (x (0 : Fin 1))
  | m+1, x => .join (pack m (fun i => x (Fin.castAdd (width m) i)))
      (pack m (fun i => x (Fin.natAdd (width m) i)))

theorem pack_root (m : ℕ) (x : Fin (width m) → X) :
    root (pack m x) = ∑ i, x i := by
  induction m with
  | zero => simp [pack, root, width]
  | succ m ih =>
    rw [pack, root, ih, ih]
    exact (Fin.sum_univ_add (a := width m) (b := width m) x).symm

omit [NormedAddCommGroup X] in
theorem pack_leaves (f : X → ℝ) (m : ℕ) (x : Fin (width m) → X) :
    leaves f (pack m x) = ∑ i, f (x i) := by
  induction m with
  | zero => simp [pack, leaves, width]
  | succ m ih =>
    rw [pack, leaves, ih, ih]
    exact (Fin.sum_univ_add (a := width m) (b := width m) (fun i => f (x i))).symm

def rows {n : ℕ} (J : Dart n → X) : List (Row X 5) :=
  List.ofFn (fun v : Fin n => pack 5 (fun i => J (v,i)))

theorem rows_root {n : ℕ} (J : Dart n → X) (x : Fin n → X)
    (h : ∀ v, ∑ i, J (v,i) = x v) :
    (rows J).map root = List.ofFn x := by
  rw [rows, List.map_ofFn]
  congr 1
  funext v
  exact (pack_root 5 _).trans (h v)

omit [NormedAddCommGroup X] in
theorem rows_leaves {n : ℕ} (J : Dart n → X) (f : X → ℝ) :
    ((rows J).map (leaves f)).sum = ∑ e, f (J e) := by
  rw [rows, List.map_ofFn, List.sum_ofFn, Fintype.sum_prod_type]
  exact sum_congr rfl (fun v _ => pack_leaves f 5 (fun i => J (v,i)))

theorem rows_cost {n : ℕ} (J : Dart n → X) {b : ℝ} (h : ∀ e, ‖J e‖ ≤ b) :
    ((rows J).map (leaves (fun x => ‖x‖))).sum ≤ n * 32 * b := by
  rw [rows_leaves]
  simpa [Dart] using (sum_le_sum (s := univ) (fun e _ => h e))

variable [NormedSpace ℝ X]

theorem scaled_flow {n : ℕ} {G : Graph n} {b t : ℝ} (H : Supports G X b)
    (ht : 0 < t) (x : Fin n → X) (hz : ∑ v, x v = 0) (hx : ∀ v, ‖x v‖ ≤ t) :
    ∃ J : Dart n → X, (∀ e, J (G.rev e) = -J e) ∧
      (∀ v, ∑ i, J (v,i) = x v) ∧ ∀ e, ‖J e‖ ≤ t * b := by
  have unit (v) : ‖t⁻¹ • x v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]
    exact hx v
  obtain ⟨J,anti,div,bd⟩ := H (fun v => t⁻¹ • x v) (by rw [← smul_sum, hz, smul_zero]) unit
  refine ⟨fun e => t • J e, fun e => by simp only [anti, smul_neg], ?_, ?_⟩
  · intro v
    rw [← smul_sum, div, smul_inv_smul₀ ht.ne']
  · intro e
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (bd e) ht.le

/-- One extra slot per original term lets us use floor plus one, including
for zero vectors. All pieces lie on the original ray. -/
theorem split_ray (x : X) {t : ℝ} (ht : 0 < t) :
    ∃ p : List X, p.sum = x ∧ (∀ y ∈ p, ‖y‖ ≤ t) ∧
      (∀ f : X → ℝ, Homog f → (p.map f).sum = f x) ∧
      (p.length : ℝ) ≤ ‖x‖ / t + 1 := by
  let m := ⌊‖x‖ / t⌋₊ + 1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  have lower : ‖x‖ / t < m := by
    simpa [m] using Nat.lt_floor_add_one (‖x‖ / t)
  refine ⟨List.replicate m ((m : ℝ)⁻¹ • x), ?_, ?_, ?_, ?_⟩
  · rw [List.sum_replicate, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hm.ne']
  · intro y hy
    rw [(List.mem_replicate.mp hy).2, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm]
    exact ((div_lt_iff₀ ht).mp lower).le
  · intro f hf
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, hf, mul_inv_cancel_left₀ hm.ne']
  · rw [List.length_replicate]
    simpa only [m, Nat.cast_add, Nat.cast_one] using
      add_le_add_right (Nat.floor_le (div_nonneg (norm_nonneg x) ht.le)) (1 : ℝ)

theorem split_list (l : List X) {t : ℝ} (ht : 0 < t) :
    ∃ p : List X, p.sum = l.sum ∧ (∀ y ∈ p, ‖y‖ ≤ t) ∧
      (∀ f : X → ℝ, Homog f → (p.map f).sum = (l.map f).sum) ∧
      (p.length : ℝ) ≤ mass l / t + l.length := by
  induction l with
  | nil => exact ⟨[], by simp [mass]⟩
  | cons x l ih =>
    obtain ⟨a,sa,ba,fa,la⟩ := split_ray x ht
    obtain ⟨p,sp,bp,fp,lp⟩ := ih
    refine ⟨a ++ p, by simp [sa, sp], ?_, ?_, ?_⟩
    · intro y hy
      exact (List.mem_append.mp hy).elim (ba y) (bp y)
    · intro f hf
      simp only [List.map_append, List.sum_append, fa f hf, fp f hf, List.map_cons, List.sum_cons]
    · rw [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        show mass (x :: l) = ‖x‖ + mass l by simp [mass], add_div]
      linarith

theorem pad {n : ℕ} (p : List X) (hp : p.length ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (bp : ∀ y ∈ p, ‖y‖ ≤ t) :
    ∃ x : Fin n → X, (∑ v, x v) = p.sum ∧ (∀ v, ‖x v‖ ≤ t) ∧
      ∀ f : X → ℝ, Homog f → ((List.ofFn x).map f).sum = (p.map f).sum := by
  let a := p ++ List.replicate (n - p.length) (0 : X)
  have len : a.length = n := by simp [a, Nat.add_sub_of_le hp]
  have sa : a.sum = p.sum := by simp [a, List.sum_replicate]
  have ba (y) (hy : y ∈ a) : ‖y‖ ≤ t := by
    rcases List.mem_append.mp hy with hy | hy
    · exact bp y hy
    · rwa [(List.mem_replicate.mp hy).2, norm_zero]
  have fa (f : X → ℝ) (hf : Homog f) : (a.map f).sum = (p.map f).sum := by
    simp [a, List.sum_replicate, homog_zero hf]
  have realize (l : List X) (h : l.length = n) : ∃ x : Fin n → X, List.ofFn x = l := by
    rw [← h]
    exact ⟨l.get, List.ofFn_get l⟩
  obtain ⟨x,hx⟩ := realize a len
  refine ⟨x, by rw [← List.sum_ofFn, hx, sa], ?_, by rw [hx]; exact fa⟩
  intro v
  apply ba
  rw [← hx]
  exact List.mem_ofFn.mpr ⟨v,rfl⟩

theorem loads (l : List X) (hz : l.sum = 0) (hm : 0 < mass l)
    {n : ℕ} (hn : l.length < n) :
    ∃ x : Fin n → X, (∑ v, x v) = 0 ∧
      (∀ v, ‖x v‖ ≤ mass l / (n - (l.length : ℝ))) ∧
      ∀ f : X → ℝ, Homog f → ((List.ofFn x).map f).sum = (l.map f).sum := by
  have gap : 0 < (n : ℝ) - l.length := sub_pos.mpr (by exact_mod_cast hn)
  have ht := div_pos hm gap
  obtain ⟨p,sp,bp,fp,lp⟩ := split_list l ht
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hm.ne', sub_add_cancel] at lp
  obtain ⟨x,sx,bx,fx⟩ := pad (n := n) p (by exact_mod_cast lp) ht.le bp
  exact ⟨x,sx.trans (sp.trans hz),bx,fun f hf => (fx f hf).trans (fp f hf)⟩

/-- Finite-size estimate before choosing the graph size or capacity slack. -/
theorem finite_routing {n : ℕ} {G : Graph n} {b : ℝ} (H : Supports G X b)
    (l : List X) (hz : l.sum = 0) (hm : 0 < mass l) (hn : l.length < n) :
    ∃ rs : List (Row X 5),
      (∀ f : X → ℝ, Homog f → ((rs.map root).map f).sum = (l.map f).sum) ∧
      (∀ f : X → ℝ, (∀ x, f (-x) = -f x) → (rs.map (leaves f)).sum = 0) ∧
      (rs.map (leaves (fun x => ‖x‖))).sum ≤
        n / ((n : ℝ) - l.length) * (32 * b * mass l) := by
  obtain ⟨x,sx,bx,fx⟩ := loads l hz hm hn
  have gap : 0 < (n : ℝ) - l.length := sub_pos.mpr (by exact_mod_cast hn)
  obtain ⟨J,anti,div,bd⟩ := scaled_flow H (div_pos hm gap) x sx bx
  refine ⟨rows J, ?_, ?_, (rows_cost J bd).trans ?_⟩
  · rw [rows_root J x div]
    exact fx
  · intro f hf
    rw [rows_leaves]
    exact edge_cancel G J anti f hf
  · exact le_of_eq (by ring)

/-- The excess over A is k*A/(n-k). One threshold works for every
larger graph, so no density condition on the available sizes is needed. -/
theorem ratio_threshold (k : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → k < n ∧
      n / ((n : ℝ) - k) * A ≤ A + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (k * A / ε)
  refine ⟨k + m, ?_⟩
  intro n hn
  have hk : k < n := by omega
  have gap : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  have large : (k : ℝ) + m < n := by exact_mod_cast hn
  have extra : k * A < ((n : ℝ) - k) * ε :=
    (div_lt_iff₀ hε).mp (by linarith)
  refine ⟨hk, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ gap]
  linarith

theorem mass_nonpos (l : List X) (hm : mass l ≤ 0) :
    mass l = 0 ∧ ∀ f : X → ℝ, Homog f → (l.map f).sum = 0 := by
  have nn (p : List X) : 0 ≤ mass p := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact norm_nonneg _
  refine ⟨le_antisymm hm (nn l), ?_⟩
  intro f hf
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [show mass (x :: l) = ‖x‖ + mass l by simp [mass]] at hm
    have hx : x = 0 := norm_le_zero_iff.mp (by linarith [nn l])
    simp [hx, homog_zero hf, ih (by linarith [norm_nonneg x])]

/-- Half the tolerance absorbs the capacity slack, half the slot overhead. -/
theorem routing_of_family {d : ℝ} (H : Family X d) : Routing X d := by
  intro l hz η hη
  by_cases hm : 0 < mass l
  · let δ := η / (64 * mass l)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨N,hN⟩ := ratio_threshold l.length (32 * (d + δ) * mass l) (half_pos hη)
    obtain ⟨n,hn,G,hG⟩ := H δ hδ N
    obtain ⟨hk,cost⟩ := hN n hn
    obtain ⟨rs,roots,cancel,bd⟩ := finite_routing hG l hz hm hk
    refine ⟨rs,roots,cancel,bd.trans (cost.trans ?_)⟩
    have eq : δ * (64 * mass l) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  · obtain ⟨eq,vanish⟩ := mass_nonpos l (le_of_not_gt hm)
    exact ⟨[], fun f hf => (vanish f hf).symm, fun _ _ => rfl, by simpa [eq] using hη.le⟩

theorem routing (H : Family X capacity) : EMG.Routing X capacity :=
  routing_of_family H

theorem linear_constant_of_family (H : Family X capacity) :
    Kzero X Constants.kappa :=
  EMG.linear_constant (routing H)


/- An alternative input format: store a single vector per edge. A bijection
between slots and signed edges records both endpoints, even for loops.
The true slot is outgoing; the false slot is incoming. -/

variable {E : Type*} {n : ℕ}

def flipSign (E : Type*) : Equiv.Perm (E × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

def incidenceGraph (s : Dart n ≃ E × Bool) : Graph n where
  rev := (s.trans (flipSign E)).trans s.symm
  twice e := by
    change s.symm (flipSign E (s (s.symm (flipSign E (s e))))) = e
    rw [Equiv.apply_symm_apply]
    simp [flipSign]
  free e h := by
    change s.symm (flipSign E (s e)) = e at h
    have eq := congrArg Prod.snd (s.symm_apply_eq.mp h)
    change (! (s e).2) = (s e).2 at eq
    cases hb : (s e).2 <;> simp [hb] at eq

def signed (s : Dart n ≃ E × Bool) (j : E → X) (e : Dart n) : X :=
  if (s e).2 then j (s e).1 else -j (s e).1

omit [NormedSpace ℝ X] in
theorem signed_reverse (s : Dart n ≃ E × Bool) (j : E → X) (e : Dart n) :
    signed s j ((incidenceGraph s).rev e) = -signed s j e := by
  change signed s j (s.symm (flipSign E (s e))) = _
  unfold signed
  rw [Equiv.apply_symm_apply]
  cases hb : (s e).2 <;> simp [flipSign, hb]

omit [NormedSpace ℝ X] in
theorem signed_bound (s : Dart n ≃ E × Bool) (j : E → X) {b : ℝ}
    (h : ∀ a, ‖j a‖ ≤ b) (e : Dart n) : ‖signed s j e‖ ≤ b := by
  unfold signed
  split
  · exact h _
  · rw [norm_neg]
    exact h _

omit [NormedSpace ℝ X] in
theorem supports_of_edges (s : Dart n ≃ E × Bool) {b : ℝ}
    (H : ∀ x : Fin n → X, (∑ v, x v) = 0 → (∀ v, ‖x v‖ ≤ 1) →
      ∃ j : E → X, (∀ v, ∑ i, signed s j (v,i) = x v) ∧ ∀ a, ‖j a‖ ≤ b) :
    Supports (incidenceGraph s) X b := by
  intro x hz hu
  obtain ⟨j,hj,bj⟩ := H x hz hu
  exact ⟨signed s j, signed_reverse s j, hj, signed_bound s j bj⟩

/-- Exact endpoint version. The edge type is automatically finite by the
incidence bijection; there is no simple-graph or connectedness assumption. -/
theorem routing_of_edges
    (H : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ (E : Type) (s : Dart n ≃ E × Bool),
      ∀ x : Fin n → X, (∑ v, x v) = 0 → (∀ v, ‖x v‖ ≤ 1) →
        ∃ j : E → X, (∀ v, ∑ i, signed s j (v,i) = x v) ∧ ∀ a, ‖j a‖ ≤ capacity) :
    EMG.Routing X capacity := by
  apply routing
  intro δ hδ N
  obtain ⟨m,hm,A,s,hs⟩ := H N
  refine ⟨m,hm,incidenceGraph s,supports_of_edges s ?_⟩
  intro x hz hu
  obtain ⟨j,hj,bj⟩ := hs x hz hu
  exact ⟨j,hj,fun a => (bj a).trans (le_add_of_nonneg_right hδ.le)⟩


end EMG.Flow
