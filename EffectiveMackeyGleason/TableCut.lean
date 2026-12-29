import EffectiveMackeyGleason.MirrorBudget
import EffectiveMackeyGleason.Elimination
import EffectiveMackeyGleason.OddFit

noncomputable section
namespace EMG.Sync
open Pricing OddFit Finset
universe u
variable {I : Type u} {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N : ℕ} {p : I → X} {f : I → ℝ}

def children (v : Fin m → I) : List (ℝ × I) :=
  List.ofFn (fun i => ((m:ℝ)⁻¹,v i))

theorem children_mass (hm : 0 < m) (v : Fin m → I) : size (children v) = 1 := by
  have k : 0 < (m:ℝ) := by exact_mod_cast hm
  simp [children,size,List.map_ofFn,List.sum_ofFn,Function.comp_def,abs_of_pos (inv_pos.mpr k),k.ne']

theorem children_vec (p : I → X) (v : Fin m → I) :
    vec p (children v) = mean (p ∘ v) := by
  simp [children,vec,List.map_ofFn,List.sum_ofFn,mean,Finset.smul_sum,Function.comp_def]

theorem children_value (f : I → ℝ) (v : Fin m → I) :
    value f (children v) = mean (f ∘ v) := by
  simp [children,value,List.map_ofFn,List.sum_ofFn,mean,mul_sum,Function.comp_def]

theorem children_potential (h : I → ℝ) (v : Fin m → I) (t : ℝ) :
    potential h (scale t (children v)) = |t| * mean (h ∘ v) := by
  simp [children,potential,scale,List.map_ofFn,List.sum_ofFn,mean,
    Function.comp_def,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)),mul_sum,mul_assoc]

variable [Fintype J] {w : J → ℝ} {weight : ℝ}

theorem common (l : List (ℝ × I)) (h : I → ℝ) (v : J → I → Fin m → I)
    (hw : ∀ j, 0 ≤ w j) (sum : ∑ j, w j = 1)
    (cap : ∀ i, (∃ c, (c,i) ∈ l) → ∑ j, w j*mean (h ∘ v j i) ≤ ratio*h i + 2*weight*(1/m))
    (sm : size l ≤ 1) (hw' : 0 ≤ weight) :
    ∃ j, potential h (replace (fun i => children (v j i)) l) ≤
      ratio*potential h l + 2*weight*(1/m) := by
  let H := fun j l => potential h (replace (fun i => children (v j i)) l)
  have aux : (∑ j, w j*H j l) ≤ ratio*potential h l + 2*weight*(1/m)*size l := by
    clear sm
    induction l with
    | nil => simp [H,replace,potential,size]
    | cons x l ih =>
      have step (j) : H j (x::l) = |x.1| * mean (h ∘ v j x.2)+H j l := by
        rw [← children_potential]
        simp [H,replace,potential]
      simp only [step,mul_add,sum_add_distrib]
      rw [show (∑ j, w j*(|x.1| * mean (h ∘ v j x.2))) =
        |x.1| * ∑ j, w j*mean (h ∘ v j x.2) by
          rw [mul_sum];apply sum_congr rfl;intros;ring]
      change _ ≤ ratio*(|x.1| * h x.2+potential h l)+2*weight*(1/m)*(|x.1|+size l)
      have rest := ih (fun i hi => by
        obtain ⟨c,hc⟩ := hi
        exact cap i ⟨c,List.mem_cons_of_mem _ hc⟩)
      have head := cap x.2 ⟨x.1, List.mem_cons_self⟩
      linarith only [rest,mul_le_mul_of_nonneg_left head (abs_nonneg x.1)]
  have hn : (univ : Finset J).Nonempty := by
    by_contra! k
    rw [Finset.not_nonempty_iff_eq_empty.mp k,sum_empty] at sum
    norm_num at sum
  obtain ⟨j,_,t⟩ := exists_min_image univ (fun j => H j l) hn
  have b := sum_le_sum (s:=univ) (fun i hi => mul_le_mul_of_nonneg_left (t i hi) (hw i))
  rw [← sum_mul,sum,one_mul] at b
  exact ⟨j,(b.trans aux).trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) sm))⟩

/-- Spectral replacements and a distribution of cuts. The pointwise
moment estimate need not hold at a common deterministic index. -/
structure Trials (p : I → X) (f : I → ℝ) (h : I → ℝ) (m : ℕ)
    (weight L B D E ε : ℝ) (ok : List (ℝ × I) → Prop) (l : List (ℝ × I)) where
  J : Type
  [fin : Fintype J]
  w : J → ℝ
  pos : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1
  v : J → I → Fin m → I
  stable : ∀ j, ok (replace (fun i => children (v j i)) l)
  moments : ∀ i, (∃ c, (c,i) ∈ l) →
    Moments.{u} m w weight (h i) (fun j => mean (h ∘ v j i))
  q : J → I → I
  compression : J → X →L[ℝ] X
  contract : ∀ j, ‖compression j‖ ≤ 1
  reflect : ∀ j i, compression j (p i) = (2:ℝ)⁻¹ • (p i + p (q j i))
  mesh : ∀ j i, ‖compression j (p i) - mean (p ∘ v j i)‖ ≤ 1/m
  odd : J → X →L[ℝ] ℝ
  bounded : ∀ j, ‖odd j‖ ≤ L
  fit : ∀ j i, |(f i-f (q j i))/2-odd j (p i)| ≤ E*ε
  pair : ∀ j i, ∃ φ : X →L[ℝ] ℝ, ‖φ‖ ≤ 2*(B+D*ε) ∧ |f i-φ (p i)| ≤ D*ε ∧
    |f (q j i)-φ (p (q j i))| ≤ D*ε ∧ ∀ k, |f (v j i k)-φ (p (v j i k))| ≤ D*ε

theorem plan_of_trials {h : I → ℝ} {L B D E ε t : ℝ}
    {good : ℕ → List (ℝ × I) → Prop} (hm : 0 < m) (hw : 0 ≤ weight) (g : X → ℝ) (hg : f = g ∘ p)
    (init : ∀ l, good 0 l) (small : ∀ i, h i ≤ weight/2)
    (trials : ∀ j < N, ∀ l, good j l → size l ≤ 1 →
      Nonempty (Trials p f h m weight L B D E ε (good (j+1)) l))
    (endFit : ∃ ψ : X →L[ℝ] ℝ, ‖ψ‖ ≤ L ∧
      ∀ l, good N l → ∀ i, (∃ c, (c,i) ∈ l) → |f i - ψ (p i)| ≤ 2.02*h i+t) :
    Nonempty (Plan p f N weight L ((E+2*D)*ε) (2*(B+D*ε)) t (1/m)) := by
  subst f
  refine ⟨⟨h,small,good,init,?_,endFit⟩⟩
  intro j hj l hl sm
  obtain ⟨r⟩ := trials j hj l hl sm
  letI := r.fin
  obtain ⟨a,ha⟩ := common l h r.v r.pos r.total
    (fun i hi => expected hm r.pos r.total (r.moments i hi)) sm hw
  refine ⟨fun i => children (r.v a i),r.compression a,r.odd a,fun _ =>
    (children_mass hm _).le,r.contract a,?_,r.bounded a,?_,ha,r.stable a⟩
  · intro i
    rw [children_vec,norm_sub_rev]
    exact r.mesh a i
  · intro i
    obtain ⟨φ,b,u,k,z⟩ := r.pair a i
    have v := r.mesh a i
    rw [r.reflect] at v
    rw [children_value,mul_one_div]
    exact comparison (g := g) (v := p ∘ r.v a i) hm (r.odd a) φ (r.fit a i) u k z b v

/-- The spectral mesh may vary. Norm bounds must be uniform, but
the distribution of reflections need only work on the current list. -/
def Schedule (p : I → X) (g : X → ℝ) (N : ℕ) (weight B D E ε t : ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℕ, 0 < m →
    ∃ (h : I → ℝ) (good : ℕ → List (ℝ × I) → Prop),
      (∀ l, good 0 l) ∧ (∀ i, h i ≤ weight/2) ∧
      (∀ j < N, ∀ l, good j l → size l ≤ 1 →
        Nonempty (Trials p (g ∘ p) h m weight L B D E ε (good (j+1)) l)) ∧
      ∃ ψ : X →L[ℝ] ℝ, ‖ψ‖ ≤ L ∧
        ∀ l, good N l → ∀ i, (∃ c, (c,i) ∈ l) → |g (p i) - ψ (p i)| ≤ 2.02*h i+t

theorem mesh_of_schedule {g : X → ℝ} {B D E ε t : ℝ}
    (hw : 0 ≤ weight) (hb : 0 ≤ B) (hd : 0 ≤ D) (he : 0 ≤ ε)
    (s : Schedule p g N weight B D E ε t) :
    ArbitraryMesh p (g ∘ p) N weight ((E+2*D)*ε) t := by
  obtain ⟨L,hl,k⟩ := s
  refine ⟨L,2*(B+D*ε),hl,by positivity,?_⟩
  intro δ hδ
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  have hp := (show (0:ℝ) < 1/δ by positivity).trans hm
  have hn : 0 < m := by exact_mod_cast hp
  obtain ⟨h,good,init,small,trials,terminal⟩ := k m hn
  refine ⟨1/m,by positivity,?_,plan_of_trials hn hw g rfl init small trials terminal⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact ((div_lt_iff₀ hδ).mp hm).le

end EMG.Sync
