import EffectiveMackeyGleason.Charges

noncomputable section
namespace EMG.BalancedCharge
open Boolean Charges Filter Finset LinearMap
open scoped Classical Topology
variable {α I : Type*} [Fintype I] {f : Set α → ℝ} {e : ℝ}

def delta (p : Set α × Set α) (a : α) : ℝ :=
  (if a ∈ p.1 then 1 else 0) - (if a ∈ p.2 then 1 else 0)
def half (f : Set α → ℝ) (p : Set α × Set α) : ℝ := (f p.1 - f p.2)/2

theorem natural (G : Family) (d : Almost f e) (P : I → Set α × Set α) (n : I → ℕ)
    (h : ∀ a, ∑ i, (n i : ℝ)*delta (P i) a = 0) :
    |∑ i, (n i : ℝ)*half f (P i)| ≤ 24*e*∑ i, (n i : ℝ) := by
  let U (x : Σ i, Fin (n i)) := (P x.1).1
  let V (x : Σ i, Fin (n i)) := (P x.1).2
  have m (a : α) : count U a = count V a := by
    apply Nat.cast_injective (R := ℝ)
    rw [← sub_eq_zero]
    unfold count
    rw [Fintype.sum_sigma,Fintype.sum_sigma]
    simp only [U,V,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_sum]
    simpa [delta,mul_sub,sum_sub_distrib] using h a
  have b := balanced_lists G d U V m rfl
  simp only [U,V,Fintype.sum_sigma,Fintype.card_sigma,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum] at b
  simp only [half,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,abs_div,abs_of_pos
    (by norm_num : (0:ℝ)<2)]
  linarith only [b]

theorem integer (G : Family) (d : Almost f e) (P : I → Set α × Set α) (n : I → ℤ)
    (h : ∀ a, ∑ i, (n i : ℝ)*delta (P i) a = 0) :
    |∑ i, (n i : ℝ)*half f (P i)| ≤ 24*e*∑ i, |(n i : ℝ)| := by
  let Q i := if 0 ≤ n i then P i else (P i).swap
  have cast (i) : ((n i).natAbs : ℝ) = |(n i : ℝ)| := by
    exact Int.cast_natAbs.trans Int.cast_abs
  have eq (g : Set α × Set α → ℝ) (hg : ∀ x, g x.swap = -g x) (i) :
      ((n i).natAbs : ℝ)*g (Q i) = (n i : ℝ)*g (P i) := by
    rw [cast]
    by_cases k : 0 ≤ n i
    · rw [abs_of_nonneg (by exact_mod_cast k : 0 ≤ (n i : ℝ))]
      simp [Q,k]
    rw [abs_of_neg (by exact_mod_cast lt_of_not_ge k : (n i : ℝ) < 0)]
    simp [Q,k,hg]
  have en := eq (half f) (by intro x; simp [half]; ring)
  have b := natural G d Q (fun i => (n i).natAbs) fun a => by
    have ed := eq (fun x => delta x a) (by intro x; simp [delta])
    simp only [ed,h]
  simp only [en] at b
  simpa only [cast] using b

theorem rational_bound (G : Family) (d : Almost f e) (P : I → Set α × Set α) (q : I → ℚ)
    (h : ∀ a, ∑ i, (q i : ℝ)*delta (P i) a = 0) :
    |∑ i, (q i : ℝ)*half f (P i)| ≤ 24*e*∑ i, |(q i : ℝ)| := by
  obtain ⟨r,z,hr,hz⟩ := denominators q
  have b := integer G d P z (by intro a; simp only [hz,mul_assoc,← mul_sum,h,mul_zero])
  simp only [hz,mul_assoc,abs_mul,abs_of_pos hr,← mul_sum] at b
  apply le_of_mul_le_mul_left _ hr
  exact b.trans_eq (by ring)

theorem real_bound (G : Family) (d : Almost f e) (P : I → Set α × Set α) (q : I → ℝ)
    (h : ∀ a, ∑ i, q i*delta (P i) a = 0) :
    |∑ i, q i*half f (P i)| ≤ 24*e*∑ i, |q i| := by
  obtain ⟨L,hL⟩ := rational_maps
  have left : Tendsto (fun n => ∑ i, (L n (q i) : ℝ) * half f (P i)) atTop
      (𝓝 (∑ i, q i * half f (P i))) :=
    tendsto_finset_sum _ fun i _ => (hL _).mul tendsto_const_nhds
  have right : Tendsto (fun n => ∑ i, |(L n (q i) : ℝ)|) atTop
      (𝓝 (∑ i, |q i|)) := tendsto_finset_sum _ fun i _ => (hL _).abs
  apply le_of_tendsto_of_tendsto left.abs ((tendsto_const_nhds (x := 24*e)).mul right)
  refine Eventually.of_forall fun n => rational_bound G d P (fun i => L n (q i)) ?_
  intro a
  have eq := congrArg (fun x => (L n x : ℝ)) (h a)
  dsimp only at eq
  rw [map_sum,map_zero] at eq
  have k (i) : (L n (q i * delta (P i) a) : ℝ) = (L n (q i) : ℝ)*delta (P i) a := by
    by_cases ha : a ∈ (P i).1 <;> by_cases hb : a ∈ (P i).2 <;> simp [delta,ha,hb]
  simpa only [Rat.cast_sum,k,Rat.cast_zero] using eq

theorem correction (G : Family) (d : Almost f e) :
    ∃ ν : (α → ℝ) →ₗ[ℝ] ℝ, ∀ p, |half f p - ν (delta p)| ≤ 24*e := by
  let P := Set α × Set α
  let T := Finsupp.linearCombination ℝ (delta (α:=α))
  let F := Finsupp.linearCombination ℝ (half f)
  let N := fun x : P →₀ ℝ => 24*e*size x
  have pos : 0 ≤ 24*e := mul_nonneg (by norm_num) d.pos
  have hom (r : ℝ) (hr : 0 < r) (x) : N (r • x) = r * N x := by
    unfold N
    rw [size_smul x r hr, mul_left_comm]
  have sub (x y) : N (x+y) ≤ N x + N y := by
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (size_add x y) pos
  have dom (x : (F.toPMap (ker T)).domain) : (F.toPMap (ker T)) x ≤ N x := by
    have hx : T x.val = 0 := x.property
    change F x.val ≤ _
    refine (le_abs_self _).trans ?_
    have u := real_bound G d (fun p : ↥x.val.support => p.val) (fun p => x.val p.val)
      (fun a => by
        have k := congrFun hx a
        simp only [T,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,Pi.zero_apply] at k
        simpa only [← Finset.sum_attach x.val.support (fun p => x.val p * delta p a)] using k)
    simp only [F,N,size,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    rw [← Finset.sum_attach x.val.support (fun p => x.val p * half f p),
      ← Finset.sum_attach x.val.support (fun p => |x.val p|)]
    exact u
  obtain ⟨L,hL,hb⟩ := exists_extension_of_le_sublinear (F.toPMap (ker T)) N hom sub dom
  have k : ker T ≤ ker (F-L) := by
    intro x hx
    exact mem_ker.mpr (sub_eq_zero.mpr (hL ⟨x,hx⟩).symm)
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨ν,eν⟩ := ((F-L).comp g).exists_extend
  have hν : ν.comp T = F-L := by
    apply DFunLike.ext
    intro x
    have v := DFunLike.congr_fun eν (T.rangeRestrict x)
    have w : T (g (T.rangeRestrict x)) = T x :=
      congrArg Subtype.val (DFunLike.congr_fun hg (T.rangeRestrict x))
    have j : g (T.rangeRestrict x) - x ∈ ker T := mem_ker.mpr (by rw [map_sub,w,sub_self])
    exact v.trans (sub_eq_zero.mp (by rw [LinearMap.comp_apply,← map_sub];exact mem_ker.mp (k j)))
  refine ⟨ν,fun p => ?_⟩
  let x := Finsupp.single p (1:ℝ)
  have u : ν (delta p) = half f p - L x := by
    simpa [x,F,T,Finsupp.linearCombination_single] using DFunLike.congr_fun hν x
  rw [u,sub_sub_cancel]
  have hn := hb (-x)
  have sn : size (-x) = size x := by simp [size,Finsupp.sum]
  unfold N at hn
  rw [map_neg,sn] at hn
  exact abs_le.mpr ⟨neg_le.mp (by simpa [N,size,x] using hn),by simpa [N,size,x] using hb x⟩

end EMG.BalancedCharge
