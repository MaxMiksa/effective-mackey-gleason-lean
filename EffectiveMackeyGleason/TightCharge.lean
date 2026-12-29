import EffectiveMackeyGleason.MixedFamily
import EffectiveMackeyGleason.TightChargePorts
import EffectiveMackeyGleason.Charges

noncomputable section
namespace EMG.TightCharge
open Finset Filter LinearMap
open Boolean (Almost count)
open Charges (denominators rational_maps OrthogonalSums atomSet join join_almost size size_add size_smul)
open scoped Classical Topology
variable {α I : Type*} [Fintype I] {f : Set α → ℝ} {e : ℝ}

theorem rational (d : Almost f e) (P : I → Set α) (q : I → ℚ)
    (h : ∀ a, (∑ i, if a ∈ P i then (q i : ℝ) else 0) = 0) :
    |∑ i, (q i : ℝ) * f (P i)| ≤ 29 * e * ∑ i, |(q i : ℝ)| := by
  obtain ⟨r,z,hr,hz⟩ := denominators q
  have b := signed family d P z (by
    intro a
    simpa only [mul_sum, mul_ite, mul_zero,hz] using congrArg (r * ·) (h a))
  simp only [hz,mul_assoc,abs_mul,abs_of_pos hr,← mul_sum] at b
  apply le_of_mul_le_mul_left _ hr
  exact b.trans_eq (by ring)

theorem real_relation (d : Almost f e) (P : I → Set α) (c : I → ℝ)
    (h : ∀ a, (∑ i, if a ∈ P i then c i else 0) = 0) :
    |∑ i, c i * f (P i)| ≤ 29 * e * ∑ i, |c i| := by
  obtain ⟨L,hL⟩ := rational_maps
  have left : Tendsto (fun n => ∑ i, (L n (c i) : ℝ) * f (P i)) atTop
      (𝓝 (∑ i, c i * f (P i))) :=
    tendsto_finset_sum _ fun i _ => (hL _).mul tendsto_const_nhds
  have right : Tendsto (fun n => ∑ i, |(L n (c i) : ℝ)|) atTop
      (𝓝 (∑ i, |c i|)) := tendsto_finset_sum _ fun i _ => (hL _).abs
  apply le_of_tendsto_of_tendsto left.abs ((tendsto_const_nhds (x := 29*e)).mul right)
  refine Eventually.of_forall fun n => rational d P (fun i => L n (c i)) ?_
  intro a
  have eq := congrArg (fun x => (L n x : ℝ)) (h a)
  simpa [map_sum,apply_ite] using eq

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Spectrum Y} {g : Y → ℝ} {b : ℝ}

theorem relation (d : Data A g b e) (o : OrthogonalSums A)
    (hr : Fields.Refinable A) (u : Finset {p // A.proj p}) (c : {p // A.proj p} → ℝ)
    (h : ∑ p ∈ u, c p • p.val = 0) :
    |∑ p ∈ u, c p * g p.val| ≤ 29 * e * ∑ p ∈ u, |c p| := by
  obtain ⟨s,ev,ha,ho,hp⟩ := hr u
  choose t ht he hv using fun p : ↥u => hp p.val p.property
  let P (p : ↥u) : Set Y := atomSet (t p)
  have eq (p : ↥u) : join s (P p) = p.val.val := by
    have ht' : s.filter (· ∈ P p) = t p := by
      ext x
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨ht p h,h⟩⟩
    unfold Charges.join
    rw [ht',he]
  have h' : ∑ p : ↥u, c p.val • p.val.val = 0 := by
    rw [← h]
    exact sum_attach u (fun p => c p • p.val)
  have rel (a : Y) : (∑ p : ↥u, if a ∈ P p then c p.val else 0) = 0 := by
    by_cases hs : a ∈ s
    · have z := congrArg (ev a) h'
      rw [map_sum,map_zero] at z
      refine Eq.trans (sum_congr rfl ?_) z
      intro p _
      rw [map_smul,smul_eq_mul]
      by_cases hu : a ∈ t p
      · rw [if_pos (show a ∈ P p from hu), (hv p a hs).1 hu, mul_one]
      · rw [if_neg (show a ∉ P p from hu), (hv p a hs).2 hu, mul_zero]
    · exact sum_eq_zero fun p _ => if_neg (fun h => hs (ht p h))
  have r := real_relation (join_almost d o s (fun a h => (ha a h).1) ho) P
    (fun p => c p.val) rel
  simp only [eq] at r
  rw [← sum_attach u (fun p => c p * g p.val), ← sum_attach u (fun p => |c p|)]
  exact r

theorem correction (d : Data A g b e) (o : OrthogonalSums A)
    (hr : Fields.Refinable A) :
    ∃ L : ({p // A.proj p} →₀ ℝ) →ₗ[ℝ] ℝ,
      (∀ x, Finsupp.linearCombination ℝ (fun p : {p // A.proj p} => p.val) x = 0 →
        L x = Finsupp.linearCombination ℝ (fun p => g p.val) x) ∧
      ∀ x, |L x| ≤ 29 * e * size x := by
  let P := {p // A.proj p}
  let T := Finsupp.linearCombination ℝ (fun p : P => p.val)
  let F := Finsupp.linearCombination ℝ (fun p : P => g p.val)
  let N := fun x : P →₀ ℝ => 29 * e * size x
  have pos : 0 ≤ 29 * e := mul_nonneg (by norm_num) d.error_nonneg
  have hom (r : ℝ) (hr' : 0 < r) (x) : N (r • x) = r * N x := by
    unfold N
    rw [size_smul x r hr', mul_left_comm]
  have sub (x y) : N (x + y) ≤ N x + N y := by
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (size_add x y) pos
  have dom (x : (F.toPMap (ker T)).domain) : (F.toPMap (ker T)) x ≤ N x := by
    have hx : T x.val = 0 := x.property
    change F x.val ≤ _
    unfold F
    rw [Finsupp.linearCombination_apply]
    refine (le_abs_self _).trans ?_
    simp only [Finsupp.sum,smul_eq_mul]
    exact relation d o hr x.val.support x.val hx
  obtain ⟨L,hL,hb⟩ := exists_extension_of_le_sublinear (F.toPMap (ker T)) N hom sub dom
  refine ⟨L,fun x hx => hL ⟨x,hx⟩,fun x => abs_le.mpr ⟨?_,hb x⟩⟩
  have hn := hb (-x)
  have eq : size (-x) = size x := by simp [size,Finsupp.sum]
  unfold N at hn
  rw [map_neg,eq] at hn
  exact neg_le.mp hn

def SharpCharge (A : Spectrum Y) : Prop :=
  ∀ (g : Y → ℝ) (b e : ℝ), Data A g b e → ∃ ν : Y → ℝ, ν 0 = 0 ∧
    (∀ p q, A.proj p → A.proj q → A.orth p q → ν (p+q) = ν p + ν q) ∧
    ∀ p, A.proj p → |g p - ν p| ≤ 29*e

theorem sharp_charge (hr : Fields.Refinable A)
    (o : OrthogonalSums A) : SharpCharge A := by
  intro g b e d
  obtain ⟨L,hL,hb⟩ := correction d o hr
  let P := {p // A.proj p}
  let T := Finsupp.linearCombination ℝ (fun p : P => p.val)
  let F := Finsupp.linearCombination ℝ (fun p : P => g p.val)
  let H := F - L
  let v (p : P) : P →₀ ℝ := Finsupp.single p 1
  have tv (p) : T (v p) = p.val := by simp [T,v,Finsupp.linearCombination_single]
  have fv (p) : F (v p) = g p.val := by simp [F,v,Finsupp.linearCombination_single]
  have agrees (x y) (h : T x = T y) : H x = H y := by
    have eq : L (x-y) = F (x-y) := hL _ (by change T (x-y) = 0; rw [map_sub,h,sub_self])
    rw [← sub_eq_zero, ← map_sub]
    exact sub_eq_zero.mpr eq.symm
  let ν := fun p => if hp : A.proj p then H (v ⟨p,hp⟩) else 0
  have at_proj (p) (hp : A.proj p) : ν p = H (v ⟨p,hp⟩) := dif_pos hp
  refine ⟨ν,?_,?_,?_⟩
  · rw [at_proj _ A.zero]
    exact (agrees _ 0 (by rw [tv,map_zero])).trans (map_zero H)
  · intro p q hp hq ho
    rw [at_proj _ (A.sum_proj hp hq ho), at_proj _ hp, at_proj _ hq, ← map_add]
    apply agrees
    rw [map_add,tv,tv,tv]
  · intro p hp
    let a : P := ⟨p,hp⟩
    rw [at_proj _ hp]
    change |g p - (F (v a) - L (v a))| ≤ _
    rw [fv, show a.val = p from rfl, sub_sub_cancel]
    have eq : size (v a) = 1 := by simp [size,v]
    simpa only [eq,mul_one] using hb (v a)

theorem fit (hr : Fields.Refinable A) (o : OrthogonalSums A)
    (d : Data A g b e) : ∃ L : Y →L[ℝ] ℝ, ∀ p, A.proj p → |g p - L p| ≤ 29*e := by
  have hb := sharp_charge hr o
  obtain ⟨ν,hz,ha,hf⟩ := hb g b e d
  have hn := d.bound_nonneg
  have he := d.error_nonneg
  have dn : Data A ν (b+29*e) 0 := by
    refine ⟨by positivity,le_rfl,hz,?_,?_⟩
    · intro p hp
      have a := abs_le.mp (hf p hp)
      have c := abs_le.mp (d.bound p hp)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro p q hp hq ho
      simp [defect,ha p q hp hq ho]
  obtain ⟨L,hL⟩ := Fields.extend_charge dn hr
  refine ⟨L,fun p hp => ?_⟩
  rw [hL p hp]
  exact hf p hp


theorem clopen_fit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D : Spectrum C(X, ℝ)} (model : Charges.ClopenModel D)
    {m : C(X, ℝ) → ℝ} (d : Data D m b e) :
    ∃ L : C(X, ℝ) →L[ℝ] ℝ, ∀ p, D.proj p → |m p - L p| ≤ 29*e :=
  fit (Charges.clopen_refinement model) (Charges.clopen_sums model) d

namespace Balanced
def delta (p : Set α × Set α) (a : α) : ℝ :=
  (if a ∈ p.1 then 1 else 0) - (if a ∈ p.2 then 1 else 0)
def half (f : Set α → ℝ) (p : Set α × Set α) : ℝ := (f p.1 - f p.2)/2



theorem natural (d : Almost f e) (P : I → Set α × Set α) (n : I → ℕ)
    (h : ∀ a, ∑ i, (n i : ℝ)*delta (P i) a = 0) :
    |∑ i, (n i : ℝ)*half f (P i)| ≤ 18*e*∑ i, (n i : ℝ) := by
  let U (x : Σ i, Fin (n i)) := (P x.1).1
  let V (x : Σ i, Fin (n i)) := (P x.1).2
  have m (a : α) : count U a = count V a := by
    apply Nat.cast_injective (R := ℝ)
    rw [← sub_eq_zero]
    unfold count
    rw [Fintype.sum_sigma,Fintype.sum_sigma]
    simp only [U,V,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_sum]
    simpa [delta,mul_sub,sum_sub_distrib] using h a
  have b := balanced_lists family d U V m rfl
  simp only [U,V,Fintype.sum_sigma,Fintype.card_sigma,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum] at b
  simp only [half,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,abs_div,abs_of_pos
    (by norm_num : (0:ℝ)<2)]
  linarith only [b]

theorem integer (d : Almost f e) (P : I → Set α × Set α) (n : I → ℤ)
    (h : ∀ a, ∑ i, (n i : ℝ)*delta (P i) a = 0) :
    |∑ i, (n i : ℝ)*half f (P i)| ≤ 18*e*∑ i, |(n i : ℝ)| := by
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
  have b := natural d Q (fun i => (n i).natAbs) fun a => by
    have ed := eq (fun x => delta x a) (by intro x; simp [delta])
    simp only [ed,h]
  simp only [en] at b
  simpa only [cast] using b

theorem rational_bound (d : Almost f e) (P : I → Set α × Set α) (q : I → ℚ)
    (h : ∀ a, ∑ i, (q i : ℝ)*delta (P i) a = 0) :
    |∑ i, (q i : ℝ)*half f (P i)| ≤ 18*e*∑ i, |(q i : ℝ)| := by
  obtain ⟨r,z,hr,hz⟩ := denominators q
  have b := integer d P z (by intro a; simp only [hz,mul_assoc,← mul_sum,h,mul_zero])
  simp only [hz,mul_assoc,abs_mul,abs_of_pos hr,← mul_sum] at b
  apply le_of_mul_le_mul_left _ hr
  exact b.trans_eq (by ring)

theorem real_bound (d : Almost f e) (P : I → Set α × Set α) (q : I → ℝ)
    (h : ∀ a, ∑ i, q i*delta (P i) a = 0) :
    |∑ i, q i*half f (P i)| ≤ 18*e*∑ i, |q i| := by
  obtain ⟨L,hL⟩ := rational_maps
  have left : Tendsto (fun n => ∑ i, (L n (q i) : ℝ) * half f (P i)) atTop
      (𝓝 (∑ i, q i * half f (P i))) :=
    tendsto_finset_sum _ fun i _ => (hL _).mul tendsto_const_nhds
  have right : Tendsto (fun n => ∑ i, |(L n (q i) : ℝ)|) atTop
      (𝓝 (∑ i, |q i|)) := tendsto_finset_sum _ fun i _ => (hL _).abs
  apply le_of_tendsto_of_tendsto left.abs ((tendsto_const_nhds (x := 18*e)).mul right)
  refine Eventually.of_forall fun n => rational_bound d P (fun i => L n (q i)) ?_
  intro a
  have eq := congrArg (fun x => (L n x : ℝ)) (h a)
  dsimp only at eq
  rw [map_sum,map_zero] at eq
  have k (i) : (L n (q i * delta (P i) a) : ℝ) = (L n (q i) : ℝ)*delta (P i) a := by
    by_cases ha : a ∈ (P i).1 <;> by_cases hb : a ∈ (P i).2 <;> simp [delta,ha,hb]
  simpa only [Rat.cast_sum,k,Rat.cast_zero] using eq

theorem linear_fit {P Z : Type*} [AddCommGroup Z] [Module ℝ Z] (D : P → Z) (m : P → ℝ)
    (he : 0 ≤ e)
    (rel : ∀ (s : Finset P) (c : P → ℝ), ∑ p ∈ s, c p • D p = 0 →
      |∑ p ∈ s, c p * m p| ≤ 18*e*∑ p ∈ s, |c p|) :
    ∃ ν : Z →ₗ[ℝ] ℝ, ∀ p, |m p - ν (D p)| ≤ 18*e := by
  let T := Finsupp.linearCombination ℝ D
  let F := Finsupp.linearCombination ℝ m
  let N := fun x : P →₀ ℝ => 18*e*size x
  have pos : 0 ≤ 18*e := mul_nonneg (by norm_num) he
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
    simp only [F,N,size,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    exact rel x.val.support x.val hx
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
  have u : ν (D p) = m p - L x := by
    simpa [x,F,T,Finsupp.linearCombination_single] using DFunLike.congr_fun hν x
  rw [u,sub_sub_cancel]
  have hn := hb (-x)
  have sn : size (-x) = size x := by simp [size,Finsupp.sum]
  unfold N at hn
  rw [map_neg,sn] at hn
  exact abs_le.mpr ⟨neg_le.mp (by simpa [N,size,x] using hn),by simpa [N,size,x] using hb x⟩

theorem correction (d : Almost f e) :
    ∃ ν : (α → ℝ) →ₗ[ℝ] ℝ, ∀ p, |half f p - ν (delta p)| ≤ 18*e := by
  apply linear_fit delta (half f) d.pos
  intro s c hx
  have u := real_bound d (fun p : ↥s => p.val) (fun p => c p.val)
    (fun a => by
      have k := congrFun hx a
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at k
      simpa only [← Finset.sum_attach s (fun p => c p * delta p a)] using k)
  rw [← sum_attach s (fun p => c p * half f p),← sum_attach s (fun p => |c p|)]
  exact u

end Balanced
end EMG.TightCharge
