import EffectiveMackeyGleason.ComplexCharts
import EffectiveMackeyGleason.Invariant

noncomputable section
namespace EMG.RayModulus
open ComplexCharts RealPlane Constants Real
open scoped Matrix.L2OpNorm InnerProductSpace ComplexConjugate

def ray (x : Space) (hx : ‖x‖ = 1) : Operator.Ray :=
  ⟨outer x,(matrix_ray _).mpr ⟨x,hx,rfl⟩⟩

def slice (A : Axes) (p : Ray) : Operator.Ray :=
  ray (embed A (vector p)) (embed_unit A _ (vector_unit p))

theorem outer_phase (x : Space) (t : ℂ) (ht : ‖t‖ = 1) :
    outer (t • x) = outer x := by
  apply Matrix.toEuclideanLin.injective
  ext v : 1
  rw [outer_action,outer_action,inner_smul_left,smul_smul,
    mul_comm _ t,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,ht]
  simp

theorem slice_project (A : Axes) (x : Vec) (hx : IsUnitVec x) :
    (slice A (project x hx)).val = outer (embed A x) := by
  change outer (embed A (vector (project x hx))) = _
  rcases (project_eq hx (vector_unit (project x hx))).mp (vector_project _).symm with h|h
  · rw [h]
  · rw [h,embed_neg]
    simpa using outer_phase (embed A x) (-1) (by simp)

theorem slice_frame (A : Axes) (p q r : Ray) (h : Poles.Frame plane.L p q r) :
    (slice A p).val + (slice A q).val + (slice A r).val = 1 :=
  resolution ⟨_,_,_,embed_unit A _ (vector_unit p),embed_unit A _ (vector_unit q),
    embed_unit A _ (vector_unit r),chart_orth A h.1,chart_orth A h.2.1,chart_orth A h.2.2⟩

theorem slice_distance (A : Axes) (p q : Ray) :
    √(1 - plane.L p q) ≤ dist (slice A p) (slice A q) := by
  have eq := overlap_project (vector_unit p) (vector_unit q)
  rw [vector_project,vector_project] at eq
  let x := embed A (vector p)
  let y := embed A (vector q)
  have hy : ‖y‖ = 1 := embed_unit A _ (vector_unit q)
  let op := fun z : Space => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (outer z))
  have act (z v : Space) : op z v = ⟪z,v⟫_ℂ • z := outer_action z v
  have est := (op y - op x).le_opNorm y
  rw [ContinuousLinearMap.sub_apply,act,act,unit_inner hy,one_smul,hy,mul_one] at est
  change √(1 - plane.L p q) ≤ dist (op x) (op y)
  rw [dist_comm,dist_eq_norm]
  change √(1 - overlap p q) ≤ ‖op y - op x‖
  rw [eq,← residual_sq A _ _ (vector_unit p) (vector_unit q),Real.sqrt_sq (norm_nonneg _)]
  rw [show ⟪x,y⟫_ℂ = (dot (vector p) (vector q) : ℂ) from embed_inner A _ _] at est
  exact est

theorem through (p q : Operator.Ray) :
    ∃ (A : Axes) (u v : Ray), slice A u = p ∧ slice A v = q ∧
      √(1 - plane.L u v) ≤ dist p q := by
  obtain ⟨x,hx,hp⟩ := operator_vector p
  obtain ⟨y,hy,hq⟩ := operator_vector q
  obtain ⟨A,u,v,t,ht,eu,ev⟩ := pair_axes x y hx hy
  have a : slice A (project u.val u.property) = p := by
    apply Subtype.ext
    rw [slice_project,eu,hp]
  have b : slice A (project v.val v.property) = q := by
    apply Subtype.ext
    rw [slice_project,ev,outer_phase _ _ ht,hq]
  refine ⟨A,_,_,a,b,?_⟩
  simpa only [a,b] using slice_distance A (project u.val u.property) (project v.val v.property)

def FrameBound (f : Operator.Ray → ℝ) (R : ℝ) : Prop :=
  ∀ p q r : Operator.Ray, p.val + q.val + r.val = 1 → |f p + f q + f r| ≤ R

variable {f : Operator.Ray → ℝ} {B R : ℝ}

theorem frame_exists : ∃ p q r : Operator.Ray, p.val + q.val + r.val = 1 := by
  let x : Space := EuclideanSpace.single 0 1
  have hx : ‖x‖ = 1 := by simp [x]
  obtain ⟨A,_⟩ := pair_axes x x hx hx
  exact ⟨ray A.x A.hx,ray A.y A.hy,ray A.z A.hz,resolution A⟩

theorem nonnegative (hf : FrameBound f R) : 0 ≤ R := by
  obtain ⟨p,q,r,h⟩ := frame_exists
  exact (abs_nonneg _).trans (hf _ _ _ h)

theorem comparison (hb : ∀ p, |f p| ≤ B) (hf : FrameBound f R) (p q : Operator.Ray) :
    ∃ a b : ℝ, |f p-a| ≤ A₃*R ∧ |f q-b| ≤ A₃*R ∧ |a-b| ≤ 2*(B+A₃*R)*dist p q := by
  have hr := nonnegative hf
  obtain ⟨A,u,v,hu,hv,hd⟩ := through p q
  obtain ⟨a,b,d,i,j,k,t⟩ := RealSlice.pair (Invariant.integration plane) hr
    (f := fun r => f (slice A r)) (fun r => hb _)
    (fun x y z h => hf _ _ _ (slice_frame A x y z h)) (RealSlice.secant plane u v hd)
  rw [hu] at i
  rw [hv] at j
  have e := real_bootstrap ((abs_nonneg _).trans i) hr t
  exact ⟨a,b,i.trans e,j.trans e,k.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩

theorem modulus (hb : ∀ p, |f p| ≤ B) (hf : FrameBound f R) (p q : Operator.Ray) :
    |f p - f q| ≤ 2*(B+A₃*R)*dist p q + 2*A₃*R := by
  obtain ⟨a,b,hp,hq,hab⟩ := comparison hb hf p q
  rw [abs_le] at hp hq hab ⊢
  constructor <;> linarith

theorem centered_frame {g : Operator.Ray → ℝ} {d : ℝ}
    (hf : FrameBound f R) (h : ∀ p, |f p - g p| ≤ d) : FrameBound g (R + 3*d) := by
  intro p q r he
  have s := abs_le.mp (hf p q r he)
  have u := abs_le.mp (h p)
  have v := abs_le.mp (h q)
  have w := abs_le.mp (h r)
  rw [abs_le]
  constructor <;> linarith

/-- Center the lower envelope and truncate to the original range. -/
theorem continuous_envelope (hb : ∀ p, |f p| ≤ B) (hf : FrameBound f R) :
    ∃ g : Operator.Ray → ℝ, Continuous g ∧ (∀ p, |g p| ≤ B) ∧
      (∀ p, |f p - g p| ≤ A₃*R) ∧ FrameBound g (R + 3*(A₃*R)) := by
  obtain ⟨p,_,_,_⟩ := frame_exists
  have hB := (abs_nonneg _).trans (hb p)
  have hR := nonnegative hf
  have hd : 0 ≤ A₃*R := by unfold A₃; positivity
  let L := 2*(B+A₃*R)
  have hL : 0 ≤ L := by unfold L; linarith
  have move (x y) : f x - f y ≤ L*dist x y + 2*A₃*R := le_of_abs_le (modulus hb hf x y)
  obtain ⟨near,ct⟩ := envelope_spec hL move
  let g := fun x => max (-B) (min B (envelope f L x + A₃*R))
  have close (x) : |f x - g x| ≤ A₃*R := by
    have lo := (near x).1
    have hi := (near x).2
    have a := abs_le.mp (hb x)
    unfold g
    have lower : f x - A₃*R ≤ max (-B) (min B (envelope f L x + A₃*R)) :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    have upper : max (-B) (min B (envelope f L x + A₃*R)) ≤ f x + A₃*R :=
      max_le (by linarith) (min_le_of_right_le (by linarith))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨g,continuous_const.max (continuous_const.min (ct.add continuous_const)),
    ?_,close,centered_frame hf close⟩
  intro x
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem reduce_to_continuous {F : Type*} (eval : F → Operator.Ray → ℝ) {K : ℝ}
    (hb : ∀ p, |f p| ≤ B) (hf : FrameBound f R)
    (fit : ∀ (g : Operator.Ray → ℝ) (r : ℝ), Continuous g → (∀ p, |g p| ≤ B) →
      FrameBound g r → ∃ a, ∀ p, |g p - eval a p| ≤ K*r) :
    ∃ a, ∀ p, |f p - eval a p| ≤ (A₃ + K*(1+3*A₃))*R := by
  obtain ⟨g,hg,bg,near,fr⟩ := continuous_envelope hb hf
  obtain ⟨a,ha⟩ := fit g _ hg bg fr
  refine ⟨a,fun p => (abs_sub_le _ (g p) _).trans ?_⟩
  exact (add_le_add (near p) (ha p)).trans_eq (by ring)

theorem unrestricted {F : Type*} (eval : F → Operator.Ray → ℝ)
    (hb : ∀ p, |f p| ≤ B) (hf : FrameBound f R)
    (fit : ∀ (g : Operator.Ray → ℝ) (r : ℝ), Continuous g → (∀ p, |g p| ≤ B) →
      FrameBound g r → ∃ a, ∀ p, |g p - eval a p| ≤ G₀*r) :
    ∃ a, ∀ p, |f p - eval a p| ≤ G₁*R := by
  obtain ⟨a,ha⟩ := reduce_to_continuous eval hb hf fit
  refine ⟨a,fun p => (ha p).trans (mul_le_mul_of_nonneg_right ?_ (nonnegative hf))⟩
  norm_num [A₃,G₀,G₁]

theorem continuous_of_exact (hb : ∀ p, |f p| ≤ B) (hf : FrameBound f 0) : Continuous f := by
  obtain ⟨g,ct,_,h,_⟩ := continuous_envelope hb hf
  have eq : f = g := by
    funext p
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h p))
  exact eq.symm ▸ ct

end EMG.RayModulus
