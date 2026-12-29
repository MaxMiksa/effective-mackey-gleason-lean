import EffectiveMackeyGleason.RayFieldEstimate
import EffectiveMackeyGleason.BorelFit

noncomputable section
namespace EMG.RayField
open Invariant BorelFit Poles MeasureTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X] {P : Invariant.Space X}
  {f : X → ℝ} {R B : ℝ}

/-- Stabilizer averaging preserves comparisons of bases sharing one line. -/
theorem profile_common (U : Unitary P) (hf : Test f)
    (pair : ∀ x y u v z, Frame P.L x y z → Frame P.L u v z →
      |f x + f y - (f u + f v)| ≤ R) (p : X) :
    Common (profile U f p) R := by
  intro a b ha hb hab
  obtain ⟨x,y,z,k,i,j,l⟩ := U.prescribed p a b ha hb hab
  obtain ⟨u,v,w,m,c,d,e⟩ := U.prescribed p (a+b) 0 (add_nonneg ha hb) le_rfl
    (by simpa using hab)
  rw [add_zero] at e
  obtain ⟨g,hg⟩ := U.shift p w z (e.trans l.symm)
  have keep (h : Motion P {p}) (r) : P.L p (act h r) = P.L p r := by
    simpa only [fixed h p (Set.mem_singleton p)] using preserve h p r
  have move (h : Motion P {p}) {x y z} (k : Frame P.L x y z) :
      Frame P.L (act h x) (act h y) (act h z) := by
    simpa only [Frame,preserve] using k
  have n := move g m
  rw [hg] at n
  have s : P.L p (act g u) = a+b := (keep g u).trans c
  have t : P.L p (act g v) = 0 := (keep g v).trans d
  rw [← s,← i,← j,← t,borel_profile_eq U hf,borel_profile_eq U hf,
    borel_profile_eq U hf,borel_profile_eq U hf]
  let F := fun x (h : Motion P {p}) => f (act h x)
  have int (x) : Integrable (F x) (prob P {p}) := (hf.comp (eval_const x)).integrable _
  change |J P {p} (F x) + J P {p} (F y) - (J P {p} (F (act g u)) +
    J P {p} (F (act g v)))| ≤ R
  rw [← map_add,← map_add,← map_sub]
  exact estimate (((int x).add (int y)).sub ((int _).add (int _)))
    (fun h => pair _ _ _ _ _ (move h k) (move h n))

variable {T : Type*} [AddCommGroup T] [Module ℝ T] {M : Fields.Model T}
  [MetricSpace {z // M.ray z}] [CompactSpace {z // M.ray z}]

theorem common_fit (A : ModelSpace M) (g : {z // M.ray z} → ℝ)
    (hg : Test g) (hr : 0 ≤ R)
    (pair : ∀ x y u v z : {z // M.ray z}, M.frame x.val y.val z.val →
      M.frame u.val v.val z.val → |g x + g y - (g u + g v)| ≤ R) :
    ∃ L : T →ₗ[ℝ] ℝ, ∀ p : {z // M.ray z}, |g p - L p.val| ≤ (65/16)*R := by
  let r : {z // M.ray z} := ⟨M.refRay 0,M.ref_mem 0⟩
  refine ⟨(weighted A.rays r g).comp (kernelMap A),fun p => ?_⟩
  obtain ⟨B,hb⟩ := hg.2
  have bound (t) (_ : t ∈ Set.Icc (0:ℝ) 1) : |profile A.geometry g p t| ≤ B := by
    let v := rep A.geometry p t
    change |J A.rays {p} (fun h => g (act h v))| ≤ B
    exact estimate ((hg.comp (eval_const _)).integrable _) (fun _ => hb _)
  have common := profile_common A.geometry hg (R := R)
    (fun x y u v z i j => pair x y u v z (A.frames _ _ _ i) (A.frames _ _ _ j)) p
  have h := reproduce_common (borel_complex_moments A.geometry hg r p) hr bound common
  rw [LinearMap.comp_apply,kernel_eq A p,abs_sub_comm,← borel_complex_pole A.geometry hg p]
  exact h

end EMG.RayField
