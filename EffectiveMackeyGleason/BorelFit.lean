import EffectiveMackeyGleason.BorelMotion

noncomputable section
namespace EMG.BorelFit
open Invariant MeasureTheory Set Poles
variable {X : Type*} [MetricSpace X] [CompactSpace X] {P : Invariant.Space X}
  {s : Set X} {f : X → ℝ}

def Test {Y : Type*} [TopologicalSpace Y] (f : Y → ℝ) : Prop :=
  @Measurable Y ℝ (borel Y) _ f ∧ ∃ B, ∀ x, |f x| ≤ B

theorem Test.comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {v : Y → ℝ}
    {u : Z → Y} (h : Test v) (k : Continuous u) : Test (fun x => v (u x)) := by
  letI := borel Y
  letI := borel Z
  letI : BorelSpace Y := ⟨rfl⟩
  letI : BorelSpace Z := ⟨rfl⟩
  obtain ⟨m,B,b⟩ := h
  exact ⟨m.comp k.measurable,B,fun _ => b _⟩

theorem Test.integrable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {v : Y → ℝ} (h : Test v) (μ : Measure Y) [IsFiniteMeasure μ] : Integrable v μ := by
  obtain ⟨m,B,b⟩ := h
  have hm : Measurable v := by rw [BorelSpace.measurable_eq (α := Y)]; exact m
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact b x

theorem estimate {v : Motion P s → ℝ} {R : ℝ} (h : Integrable v (prob P s))
    (b : ∀ g, |v g| ≤ R) : |J P s v| ≤ R := by
  rw [integral_eq_of_int h]
  have l := integral_mono (μ := prob P s) (integrable_const (-R)) h
    (fun g => (abs_le.mp (b g)).1)
  have r := integral_mono (μ := prob P s) h (integrable_const R)
    (fun g => (abs_le.mp (b g)).2)
  exact abs_le.mpr ⟨by simpa using l,by simpa using r⟩

theorem borel_orbit (hf : Test f) (g : Motion P s) (x : X) :
    mean P s (act g x) f = mean P s x f := by
  have test (y) : Test (fun h : Motion P s => f (act h y)) := hf.comp (eval_const y)
  change J P s (fun h => f (act h (act g x))) = J P s (fun h => f (act h x))
  rw [integral_eq_of_int ((test _).integrable _),integral_eq_of_int ((test _).integrable _)]
  exact right_borel (test x).1 (test x).2 g

theorem borel_positive_orbit (hf : Test f) (r : X)
    (h : ∀ z, 0 ≤ mean P s z f) : 0 ≤ mean P ∅ r f := by
  let F := fun (g : Motion P ∅) (u : Motion P s) => f (act u (act g r))
  have ct : Test (Function.uncurry F) :=
    hf.comp (eval.comp (continuous_snd.prodMk ((eval_const r).comp continuous_fst)))
  have a (g) : 0 ≤ ∫ u, F g u ∂prob P s := by
    have t : Test (F g) := hf.comp (eval_const _)
    rw [← integral_eq_of_int (t.integrable _)]
    exact h _
  have b (u) : (∫ g, F g u ∂prob P ∅) = mean P ∅ r f := by
    let v : Motion P ∅ := (⟨(show ↥(motions P s) from u).val,preserve u,by simp⟩ :
      ↥(motions P ∅))
    have t : Test (fun g : Motion P ∅ => f (act g r)) := hf.comp (eval_const _)
    change _ = J P ∅ (fun g => f (act g r))
    rw [integral_eq_of_int (t.integrable _)]
    exact integral_mul_left_eq_self (fun g => f (act g r)) v
  have k : 0 ≤ ∫ g, (∫ u, F g u ∂prob P s) ∂prob P ∅ := integral_nonneg a
  rw [integral_integral_swap (ct.integrable _)] at k
  simp_rw [b] at k
  simpa using k

omit [CompactSpace X] in
theorem test_aux (U : Unitary P) (hf : Test f) (x : X) (a b c d e : ℝ) :
    Test (fun z => complex_test a b c d e (P.L x z) (f z)) := by
  let F : ℝ × ℝ → ℝ := fun z => complex_test a b c d e z.1 z.2
  have t : Continuous F := by unfold F complex_test Radial.kernel; fun_prop
  obtain ⟨m,B,k⟩ := hf
  constructor
  · letI := borel X
    letI : BorelSpace X := ⟨rfl⟩
    exact t.measurable.comp ((row P x).measurable.prodMk m)
  · obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-B) B)).exists_bound_of_continuousOn t.continuousOn
    exact ⟨C,fun z => (Real.norm_eq_abs _).symm.trans_le
      (hC (P.L x z,f z) ⟨U.range _ _,abs_le.mp (k z)⟩)⟩

theorem borel_frame_sum {R : ℝ} (hf : Test f) (b : Estimate P f R)
    (s : Set X) {x y z : X} (k : Frame P.L x y z) :
    |mean P s x f + mean P s y f + mean P s z f| ≤ R := by
  let F := fun x (g : Motion P s) => f (act g x)
  have c (x) : Integrable (F x) (prob P s) := (hf.comp (eval_const x)).integrable _
  change |J P s (F x) + J P s (F y) + J P s (F z)| ≤ R
  rw [← map_add,← map_add]
  apply estimate (((c x).add (c y)).add (c z))
  intro g
  apply b
  unfold Frame
  exact ⟨(preserve g _ _).trans k.1,(preserve g _ _).trans k.2.1,(preserve g _ _).trans k.2.2⟩

theorem borel_profile_eq (U : Unitary P) (hf : Test f) (x z : X) :
    profile U f x (P.L x z) = mean P {x} z f := by
  have k : P.L x (rep U x (P.L x z)) = P.L x z := by
    rw [rep,dif_pos (U.range _ _)]
    exact (latitude_exists U _ _ (U.range x z)).choose_spec
  obtain ⟨g,h⟩ := U.shift x _ _ k
  exact ((borel_orbit hf g _).symm.trans (by rw [h]))

theorem borel_complex_pole (U : Unitary P) (hf : Test f) (x : X) : profile U f x 1 = f x := by
  have e := borel_profile_eq U hf x x
  rw [(P.unit _ _).mpr rfl] at e
  rw [e]
  change J P {x} (fun g => f (act g x)) = f x
  simp only [fixed _ x (mem_singleton x),const]

theorem borel_complex_triple (U : Unitary P) {R : ℝ} (hf : Test f) (bound : Estimate P f R)
    (x : X) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (eq : a+b+c = 1) :
    |profile U f x a + profile U f x b + profile U f x c| ≤ R := by
  obtain ⟨u,v,w,k,i,j,l⟩ := U.prescribed x a b ha hb (by linarith)
  have m : P.L x w = c := by linarith
  rw [← i,← j,← m,borel_profile_eq U hf,borel_profile_eq U hf,borel_profile_eq U hf]
  exact borel_frame_sum (P := P) hf bound _ k

theorem borel_complex_mean_bound (U : Unitary P) {R : ℝ} (hf : Test f) (b : Estimate P f R) (r : X) :
    |3*weighted P r f (fun _ => 1)| ≤ R := by
  obtain ⟨x,y,k⟩ := complete_frame U r
  have h := borel_frame_sum (P := P) hf b ∅ k
  have eq (w) : mean P ∅ w f = mean P ∅ r f := by
    obtain ⟨g,e⟩ := U.move r w
    exact e ▸ borel_orbit hf g r
  rw [eq x,eq y] at h
  change |3*mean P ∅ r (1*f)| ≤ R
  rw [one_mul]
  exact (by convert h using 2; ring)

theorem borel_complex_test_orbit (U : Unitary P) (hf : Test f) (x z : X) (a b c d e : ℝ) :
    mean P {x} z (fun y => complex_test a b c d e (P.L x y) (f y)) =
      complex_test a b c d e (P.L x z) (profile U f x (P.L x z)) := by
  rw [borel_profile_eq U hf]
  let t := P.L x z
  have h (g : Motion P {x}) : P.L x (act g z) = t := by
    simpa only [fixed g x (mem_singleton x)] using preserve g x z
  change J P {x} (fun g => complex_test a b c d e (P.L x (act g z)) (f (act g z))) =
    complex_test a b c d e t (J P {x} (fun g => f (act g z)))
  simp only [h]
  let F := fun g : Motion P {x} => f (act g z)
  change J P {x} ((fun _ => a+b*t+c*t^2) + (d*Radial.kernel t) • F +
    (fun _ => e*t*Radial.kernel t)) = _
  rw [map_add,map_add,map_smul,const,const,smul_eq_mul]
  rfl

theorem borel_complex_moments (U : Unitary P) (hf : Test f) (r x : X) :
    Radial.Moments (profile U f x)
      (weighted P r f (fun z => Radial.kernel (P.L x z))) := by
  intro a b c d e pos
  let F := fun z => complex_test a b c d e (P.L x z) (f z)
  have h : Test F := test_aux U hf x a b c d e
  have k := borel_positive_orbit (P := P) (s := {x}) h r (fun z => by
    unfold F
    rw [borel_complex_test_orbit U hf]
    exact pos _ (U.range x z))
  let w := fun z => Radial.kernel (P.L x z)
  have eq : F = (fun _ => a) + b • P.L x + c • ((P.L x)^2) + d • (w*f) +
      e • ((12:ℝ) • ((P.L x)^2) - (3:ℝ) • P.L x) := by
    funext z
    simp only [F,complex_test,w,Radial.kernel,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
      Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    ring
  rw [eq] at k
  simp only [map_add,map_sub,map_smul,smul_eq_mul,Invariant.normalize,complex_second U,complex_fourth U] at k
  change 0 ≤ a+b/3+c/6+d*mean P ∅ r (w*f)+e
  linarith only [k]


variable {T : Type*} [AddCommGroup T] [Module ℝ T] {M : Fields.Model T}
  [MetricSpace {z // M.ray z}] [CompactSpace {z // M.ray z}]

theorem averages (A : ModelSpace M) (g : T → ℝ) (B R : ℝ)
    (hg : Test (fun x : {z // M.ray z} => g x))
    (hb : ∀ x, M.ray x → |g x| ≤ B) (hf : Radial.FrameBound M g R) :
    Nonempty (Radial.Averages M g B R) := by
  classical
  let r : {z // M.ray z} := ⟨M.refRay 0,M.ref_mem 0⟩
  let F : {z // M.ray z} → ℝ := fun z => g z
  let W := weighted A.rays r F
  let u : T → {z // M.ray z} := fun x => if h : M.ray x then ⟨x,h⟩ else r
  have est : Estimate A.rays F R := fun x y z k => hf _ _ _ (A.frames x y z k)
  refine ⟨⟨W.comp (kernelMap A),W (fun _ => 1),borel_complex_mean_bound A.geometry hg est r,
    fun x => profile A.geometry F (u x),?_,?_,?_,?_⟩⟩
  · intro x hx
    change profile A.geometry F (u x) 1 = g x
    rw [borel_complex_pole (f := F) A.geometry hg]
    simp only [u,dif_pos hx,F]
  · intro x _ t _
    let v := rep A.geometry (u x) t
    change |J A.rays {u x} (fun h => F (act h v))| ≤ B
    exact estimate ((hg.comp (eval_const _)).integrable _) (fun h => hb _ (act h v).property)
  · intro x _
    exact borel_complex_triple A.geometry hg est (u x)
  · intro x hx
    rw [LinearMap.comp_apply,kernel_eq A (⟨x,hx⟩ : {z // M.ray z})]
    simp only [u,dif_pos hx]
    exact borel_complex_moments A.geometry hg r _


end EMG.BorelFit
