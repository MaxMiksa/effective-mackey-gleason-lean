import EffectiveMackeyGleason.IntegralFlow
import EffectiveMackeyGleason.Constants

noncomputable section
namespace EMG.RegularGraph

open Finset

/-- Both families of arcs are indexed by their initial vertices. -/
structure Routing (n : ℕ) where
  fwd : Fin 4 → Equiv.Perm (Fin n)
  rev : Fin 3 → Equiv.Perm (Fin n)
  route : ∀ a b : Fin n → ℕ, (∀ i, a i ≤ 1) → (∀ i, b i ≤ 1) →
    (∑ i, a i) = ∑ i, b i →
    ∃ x : Fin 4 → Fin n → ℕ, ∃ y : Fin 3 → Fin n → ℕ,
      (∀ k i, x k i ≤ 1) ∧ (∀ k i, y k i ≤ 1) ∧
      (∀ i, a i + ∑ k, y k ((rev k).symm i) = ∑ k, x k i) ∧
      (∀ j, b j + ∑ k, y k j = ∑ k, x k ((fwd k).symm j))

variable {n : ℕ}

def Regular (w : Fin n → Fin n → ℕ) (d : ℕ) : Prop :=
  (∀ i, ∑ j, w i j = d) ∧ (∀ j, ∑ i, w i j = d)

def Gap (w : Fin n → Fin n → ℕ) : Prop :=
  ∀ u v : Fin n → ℝ, (∑ i, u i) + (∑ j, v j) = 0 →
    (7 - 2 * Real.sqrt 6) * ((∑ i, u i ^ 2) + ∑ j, v j ^ 2) ≤
      ∑ i, ∑ j, (w i j : ℝ) * (u i - v j) ^ 2

def MSS : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ w : Fin n → Fin n → ℕ, Regular w 7 ∧ Gap w

/-- The one-sided adjacency estimate on the complement of the constant vector
suffices; no lower bound on the negative eigenvalues is used. -/
theorem gap_of_adjacency {w : Fin n → Fin n → ℕ} (hw : Regular w 7)
    (hadj : ∀ u v : Fin n → ℝ, (∑ i, u i) + (∑ j, v j) = 0 →
      2 * (∑ i, ∑ j, (w i j : ℝ) * u i * v j) ≤
        2 * Real.sqrt 6 * ((∑ i, u i ^ 2) + ∑ j, v j ^ 2)) : Gap w := by
  intro u v huv
  have rows (i) : ∑ j, (w i j : ℝ) = 7 := by exact_mod_cast hw.1 i
  have cols (j) : ∑ i, (w i j : ℝ) = 7 := by exact_mod_cast hw.2 j
  have left : (∑ i, ∑ j, (w i j : ℝ) * u i ^ 2) = 7 * ∑ i, u i ^ 2 := by
    simp only [← sum_mul, rows, mul_sum]
  have right : (∑ i, ∑ j, (w i j : ℝ) * v j ^ 2) = 7 * ∑ j, v j ^ 2 := by
    rw [sum_comm]
    simp only [← sum_mul, cols, mul_sum]
  have energy (i j) : (w i j : ℝ) * (u i - v j) ^ 2 =
      w i j * u i ^ 2 + w i j * v j ^ 2 - 2 * (w i j * u i * v j) := by ring
  simp only [energy, sum_sub_distrib, sum_add_distrib, left, right, ← mul_sum]
  linarith only [hadj u v huv]

/-- Double counting with multiplicities gives Hall's inequality on the support. -/
theorem perfect {w : Fin n → Fin n → ℕ} {d : ℕ} (hw : Regular w (d+1)) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, 0 < w i (p i) := by
  let T := fun i => univ.filter (fun j => 0 < w i j)
  have hall (S : Finset (Fin n)) : #S ≤ #(S.biUnion T) := by
    have row (i) (hi : i ∈ S) : ∑ j ∈ S.biUnion T, w i j = d+1 := by
      rw [← hw.1 i]
      apply sum_subset (subset_univ _)
      intro j _ hj
      exact Nat.eq_zero_of_not_pos fun h => hj
        (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    have col (j) : ∑ i ∈ S, w i j ≤ d+1 :=
      (sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le (w i j))).trans_eq (hw.2 j)
    have h : #S * (d+1) ≤ #(S.biUnion T) * (d+1) := by
      calc
        _ = ∑ i ∈ S, ∑ j ∈ S.biUnion T, w i j := by
          rw [sum_congr rfl row, sum_const, smul_eq_mul]
        _ = ∑ j ∈ S.biUnion T, ∑ i ∈ S, w i j := sum_comm
        _ ≤ ∑ _j ∈ S.biUnion T, (d+1) := sum_le_sum (fun j _ => col j)
        _ = _ := by rw [sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos d)
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩),
    fun i => (mem_filter.mp (hf i)).2⟩

/-- The identity for all edge weights retains the full multiplicity matrix. -/
theorem factorization {d : ℕ} {w : Fin n → Fin n → ℕ} (hw : Regular w d) :
    ∃ p : Fin d → Equiv.Perm (Fin n), ∀ g : Fin n → Fin n → ℝ,
      (∑ i, ∑ j, (w i j : ℝ) * g i j) = ∑ k, ∑ i, g i (p k i) := by
  induction d generalizing w with
  | zero =>
    have hz (i j) : w i j = 0 :=
      Nat.eq_zero_of_le_zero ((single_le_sum (f := w i) (fun _ _ => Nat.zero_le _)
        (mem_univ j)).trans_eq (hw.1 i))
    exact ⟨Fin.elim0, fun g => by simp [hz]⟩
  | succ d ih =>
    obtain ⟨p, hp⟩ := perfect hw
    let u := fun i j => w i j - if p i = j then 1 else 0
    have eq (i j) : w i j = u i j + if p i = j then 1 else 0 := by
      unfold u
      split
      · subst j
        have := hp i
        omega
      · simp
    have hu : Regular u d := by
      constructor
      · intro i
        have h := hw.1 i
        simp only [eq i, sum_add_distrib, sum_ite_eq, mem_univ, if_true] at h
        exact Nat.add_right_cancel h
      · intro j
        have h := hw.2 j
        simp only [eq, sum_add_distrib, Equiv.apply_eq_iff_eq_symm_apply, sum_ite_eq',
          mem_univ, if_true] at h
        exact Nat.add_right_cancel h
    obtain ⟨q, hq⟩ := ih hu
    refine ⟨Fin.cons p q, fun g => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← hq]
    rw [add_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [eq i, Nat.cast_add, add_mul, sum_add_distrib]
    simp [ite_mul]

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n

abbrev Arc (n : ℕ) := (Fin 4 × Fin n) ⊕ (Fin 3 × Fin n)

def origin : Arc n → Vertex n :=
  Sum.elim (fun e => Sum.inl e.2) (fun e => Sum.inr e.2)

variable (p : Fin 4 → Equiv.Perm (Fin n)) (q : Fin 3 → Equiv.Perm (Fin n))

def dest : Arc n → Vertex n :=
  Sum.elim (fun e => Sum.inr (p e.1 e.2)) (fun e => Sum.inl (q e.1 e.2))

def SpectralBound (c : ℝ) : Prop :=
  ∀ u : Vertex n → ℝ, (∑ v, u v) = 0 →
    c * (∑ v, u v ^ 2) ≤ ∑ e, (u (origin e) - u (dest p q e)) ^ 2

def OrientedGap : Prop := SpectralBound p q 2

/-- Forgetting the directions recovers every edge multiplicity, as witnessed
by testing against arbitrary functions on ordered left-right pairs. -/
def Represents (w : Fin n → Fin n → ℕ) : Prop :=
  ∀ g : Fin n → Fin n → ℝ, (∑ i, ∑ j, (w i j : ℝ) * g i j) =
    (∑ k, ∑ i, g i (p k i)) + ∑ k, ∑ j, g (q k j) j

theorem transport_gap {w : Fin n → Fin n → ℕ} (rep : Represents p q w) (hg : Gap w) :
    SpectralBound p q (7 - 2 * Real.sqrt 6) := by
  intro u hu
  have h := hg (fun i => u (.inl i)) (fun j => u (.inr j))
    (by rwa [Fintype.sum_sum_type] at hu)
  rw [rep (fun i j => (u (.inl i) - u (.inr j)) ^ 2)] at h
  rw [Fintype.sum_sum_type]
  apply h.trans_eq
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [origin, dest, sub_sq_comm]

theorem orient_preserving {w : Fin n → Fin n → ℕ} (hw : Regular w 7) (hg : Gap w) :
    ∃ f : Fin 4 → Equiv.Perm (Fin n), ∃ r : Fin 3 → Equiv.Perm (Fin n),
      Represents f r w ∧ OrientedGap f r := by
  obtain ⟨m, hm⟩ := factorization hw
  let f := fun k : Fin 4 => m (Fin.castAdd 3 k)
  let r := fun k : Fin 3 => (m (Fin.natAdd 4 k)).symm
  have rep : Represents f r w := by
    intro g
    rw [hm, Fin.sum_univ_add (a := 4) (b := 3)]
    apply congrArg₂ (· + ·) rfl
    apply sum_congr rfl
    intro k _
    apply Fintype.sum_equiv (m (Fin.natAdd 4 k))
    intro i
    simp [r]
  refine ⟨f, r, rep, ?_⟩
  intro u hu
  have gap : 2 ≤ 7 - 2 * Real.sqrt 6 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_right gap (sum_nonneg fun v _ => sq_nonneg (u v)))
  exact transport_gap f r rep hg u hu

theorem orient {w : Fin n → Fin n → ℕ} (hw : Regular w 7) (hg : Gap w) :
    ∃ f : Fin 4 → Equiv.Perm (Fin n), ∃ r : Fin 3 → Equiv.Perm (Fin n),
      OrientedGap f r := by
  obtain ⟨f, r, _, ho⟩ := orient_preserving hw hg
  exact ⟨f, r, ho⟩

theorem imbalance (u : Vertex n → ℝ) :
    (∑ e, (u (origin e) - u (dest p q e))) =
      (∑ i : Fin n, u (.inl i)) - ∑ j : Fin n, u (.inr j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [origin, dest, Sum.elim_inl, Sum.elim_inr, sum_sub_distrib]
  have hp (k) : ∑ i, u (.inr (p k i)) = ∑ j : Fin n, u (.inr j) :=
    Equiv.sum_comp (p k) (fun j => u (.inr j))
  have hq (k) : ∑ j, u (.inl (q k j)) = ∑ i : Fin n, u (.inl i) :=
    Equiv.sum_comp (q k) (fun i => u (.inl i))
  simp only [hp, hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- Center the indicator before applying the quadratic form estimate. -/
theorem spectral_boundary {c : ℝ} (hn : 0 < n) (hg : SpectralBound p q c) (z : Vertex n → ℝ)
    (hz : ∀ v, z v = 0 ∨ z v = 1) :
    c * (∑ v, z v) * (1 - (∑ v, z v) / (2 * n)) ≤
      ∑ e, (z (origin e) - z (dest p q e)) ^ 2 := by
  let s := ∑ v, z v
  let m := s / (2 * n)
  have hn' : (0 : ℝ) < 2 * n := by positivity
  have hm : 2 * (n : ℝ) * m = s := mul_div_cancel₀ s hn'.ne'
  have hc : (Fintype.card (Vertex n) : ℝ) = 2 * n := by
    simp [Vertex, two_mul]
  have hmean : ∑ v : Vertex n, (z v - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc, hm]
    exact sub_self s
  have hsq (v) : (z v - m) ^ 2 = z v - 2 * m * z v + m ^ 2 := by
    rcases hz v with h | h <;> rw [h] <;> ring
  have hv : (∑ v, (z v - m) ^ 2) = s - s * m := by
    simp only [hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul, hc]
    change s - 2 * m * s + 2 * n * m ^ 2 = _
    nlinarith only [congrArg (fun a => a * m) hm]
  have h := hg (fun v => z v - m) hmean
  simp only [sub_sub_sub_cancel_right, hv] at h
  change c * s * (1 - m) ≤ _
  rw [mul_assoc, mul_sub s, mul_one]
  exact h

theorem boundary (hn : 0 < n) (hg : OrientedGap p q) (z : Vertex n → ℝ)
    (hz : ∀ v, z v = 0 ∨ z v = 1) :
    min (∑ v, z v) (2 * n - ∑ v, z v) ≤
      ∑ e, (z (origin e) - z (dest p q e)) ^ 2 := by
  let s := ∑ v, z v
  let m := s / (2 * n)
  have hn' : (0 : ℝ) < 2 * n := by positivity
  have hm : 2 * (n : ℝ) * m = s := mul_div_cancel₀ s hn'.ne'
  have h := spectral_boundary p q (c := 2) hn hg z hz
  change 2 * s * (1 - m) ≤ _ at h
  refine le_trans ?_ h
  have pos : 0 ≤ s := sum_nonneg fun v _ => by rcases hz v with H | H <;> simp [H]
  have bd : s ≤ 2 * n := by
    calc
      _ ≤ ∑ _v : Vertex n, (1 : ℝ) :=
        sum_le_sum fun v _ => by rcases hz v with H | H <;> simp [H]
      _ = _ := by simp [two_mul]
  change min s (2 * n - s) ≤ _
  by_cases small : m ≤ 1 / 2
  · exact (min_le_left _ _).trans (by nlinarith)
  · apply (min_le_right _ _).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr bd) (sub_nonneg.mpr (le_of_not_ge small))]

def flag (S : Finset (Vertex n)) (v : Vertex n) : ℝ :=
  if v ∈ S then 1 else 0

theorem flag_values (S : Finset (Vertex n)) (v : Vertex n) :
    flag S v = 0 ∨ flag S v = 1 := by
  unfold flag
  split <;> simp

theorem capacity_identity (S : Finset (Vertex n)) :
    2 * (IntegralFlow.capacity origin (dest p q) S : ℝ) =
      (∑ e, (flag S (origin e) - flag S (dest p q e)) ^ 2) +
      ((∑ i : Fin n, flag S (.inl i)) - ∑ j : Fin n, flag S (.inr j)) := by
  rw [← imbalance p q, IntegralFlow.capacity, Int.cast_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : origin e ∈ S <;> by_cases k : dest p q e ∈ S <;> norm_num [flag, h, k]

theorem capacity_bound (hn : 0 < n) (hg : OrientedGap p q) (S : Finset (Vertex n)) :
    min (∑ i : Fin n, flag S (.inl i)) (n - ∑ j : Fin n, flag S (.inr j)) ≤
      (IntegralFlow.capacity origin (dest p q) S : ℝ) := by
  have h := boundary p q hn hg (flag S) (flag_values S)
  rw [Fintype.sum_sum_type] at h
  rcases min_le_iff.mp h with h | h
  · apply (min_le_left _ _).trans
    linarith only [h, capacity_identity p q S]
  · apply (min_le_right _ _).trans
    linarith only [h, capacity_identity p q S]

def supply (a b : Fin n → ℕ) : Vertex n → ℤ :=
  Sum.elim (fun i => (a i : ℤ)) (fun j => -(b j : ℤ))

theorem supply_zero {a b : Fin n → ℕ} (hab : (∑ i, a i) = ∑ i, b i) :
    ∑ v, supply a b v = 0 := by
  rw [Fintype.sum_sum_type]
  simp [supply, ← Nat.cast_sum, hab]

theorem supply_bound {a b : Fin n → ℕ} (ha : ∀ i, a i ≤ 1) (hb : ∀ j, b j ≤ 1)
    (hab : (∑ i, a i) = ∑ i, b i) (S : Finset (Vertex n)) :
    ((∑ v ∈ S, supply a b v : ℤ) : ℝ) ≤
      min (∑ i : Fin n, flag S (.inl i)) (n - ∑ j : Fin n, flag S (.inr j)) := by
  have he : ((∑ v ∈ S, supply a b v : ℤ) : ℝ) =
      (∑ i, flag S (.inl i) * a i) - ∑ j, flag S (.inr j) * b j := by
    have hs : S = univ.filter (fun v => v ∈ S) := by ext; simp
    conv_lhs => rw [hs, sum_filter, Fintype.sum_sum_type]
    simp [supply, flag, ite_mul, sub_eq_add_neg]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  rw [he]
  have bound (u : Fin n → ℝ) (hu : ∀ i, u i = 0 ∨ u i = 1)
      (c : Fin n → ℕ) (hc : ∀ i, c i ≤ 1) :
      (0 ≤ ∑ i, u i * c i) ∧ (∑ i, u i * c i) ≤ (∑ i, u i) ∧
      (∑ i, u i * c i) ≤ (∑ i, (c i : ℝ)) ∧
      (∑ i, (c i : ℝ)) - (∑ i, u i * c i) ≤ n - ∑ i, u i := by
    have hc' (i) : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i
    refine ⟨sum_nonneg ?_, sum_le_sum ?_, sum_le_sum ?_, ?_⟩
    · intro i _
      rcases hu i with h | h <;> simp [h]
    · intro i _
      rcases hu i with h | h <;> simp [h, hc']
    · intro i _
      rcases hu i with h | h <;> simp [h]
    · have hn : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      rw [hn, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      rcases hu i with h | h <;> simp [h, hc']
  obtain ⟨_, al, atot, _⟩ := bound (fun i => flag S (.inl i)) (fun i => flag_values _ _) a ha
  obtain ⟨bz, _, _, br⟩ := bound (fun i => flag S (.inr i)) (fun i => flag_values _ _) b hb
  have eq : (∑ i, (a i : ℝ)) = ∑ i, (b i : ℝ) := by exact_mod_cast hab
  exact le_min (by linarith only [al, bz]) (by linarith only [atot, eq, br])

theorem routing_of_gap (hn : 0 < n) (hg : OrientedGap p q) :
    Nonempty (Routing n) := by
  refine ⟨⟨p, q, ?_⟩⟩
  intro a b ha hb hab
  have cuts (S : Finset (Vertex n)) :
      ∑ v ∈ S, supply a b v ≤ IntegralFlow.capacity origin (dest p q) S := by
    have h := (supply_bound ha hb hab S).trans (capacity_bound p q hn hg S)
    exact_mod_cast h
  obtain ⟨x, hx, he⟩ := IntegralFlow.of_cuts origin (dest p q) (supply a b)
    (supply_zero hab) cuts
  refine ⟨fun k i => x (.inl (k,i)), fun k j => x (.inr (k,j)),
    fun k i => hx _, fun k j => hx _, ?_, ?_⟩
  · intro i
    have h := he (.inl i)
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, origin, dest, supply,
      Equiv.apply_eq_iff_eq_symm_apply] at h
    have e := (sub_eq_iff_eq_add.mp h).symm
    exact_mod_cast e
  · intro j
    have h := he (.inr j)
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, origin, dest, supply,
      Equiv.apply_eq_iff_eq_symm_apply] at h
    have e : (b j : ℤ) + (∑ k : Fin 3, (x (.inr (k,j)) : ℤ)) =
        ∑ k : Fin 4, (x (.inl (k,(p k).symm j)) : ℤ) := by linarith only [h]
    exact_mod_cast e

theorem routing_family (h : MSS) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Nonempty (Routing n) := by
  obtain ⟨n, hn, w, hw, hg⟩ := h N
  obtain ⟨f, r, ho⟩ := orient hw hg
  exact ⟨n, hn, routing_of_gap f r (Nat.zero_le N |>.trans_lt hn) ho⟩

end EMG.RegularGraph
