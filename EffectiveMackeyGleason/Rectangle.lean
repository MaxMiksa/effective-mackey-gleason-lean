import EffectiveMackeyGleason.RectanglePath

noncomputable section
namespace EMG.Operator
open Finset
variable {M : Type*} [CStarAlgebra M] {e f x y p q : M}

variable {F : sa M → ℝ} {u T : ℝ} {a b c d : M}

def cornerMap (he : Projection e) : sa M →ₗ[ℝ] sa M where
  toFun z := ⟨e*z.val*e,by
    show star _ = _
    have hz : IsSelfAdjoint z.val := z.property
    rw [star_mul,star_mul,he.1,hz,mul_assoc]⟩
  map_add' z w := by
    apply Subtype.ext
    change e*(z.val+w.val)*e = e*z.val*e + e*w.val*e
    rw [mul_add,add_mul]
  map_smul' r z := by
    apply Subtype.ext
    change e*(r • z.val)*e = r • (e*z.val*e)
    rw [mul_smul_comm,smul_mul_assoc]

theorem corner_fixed (he : Projection e) (z : sa M) (h : e*z.val = z.val) :
    cornerMap he z = z := by
  have k := congrArg star h
  have hz : IsSelfAdjoint z.val := z.property
  rw [star_mul,he.1,hz] at k
  exact Subtype.ext (show e*z.val*e = z.val by rw [h,k])

def FullCut (e : M) : Prop := ∃ v : M, star v*v = 1 ∧ v*star v = e

structure Halves (e a b : M) : Prop where
  left : Projection a
  right : Projection b
  zero : a*b = 0
  total : a+b = e
  fullLeft : FullCut a
  fullRight : FullCut b

theorem Halves.swap (w : Halves e a b) : Halves e b a :=
  ⟨w.right,w.left,reverse_zero w.left w.right w.zero,(add_comm _ _).trans w.total,
    w.fullRight,w.fullLeft⟩

theorem Halves.sub (w : Halves e a b) : a*e = a := by
  rw [← w.total,mul_add,w.left.2,w.zero,add_zero]

theorem Halves.disjoint (w : Halves e a b) (ef : e*f = 0) : a*f = 0 := by
  rw [← w.sub,mul_assoc,ef,mul_zero]

def ReducingHalves (e : M) : Prop :=
  ∀ z : M, IsSelfAdjoint z → e*z = z → ∃ a b, Halves e a b ∧ a*z = z*a

def SpareCopies (F : sa M → ℝ) (T u : ℝ) : Prop :=
  ∀ p : M, ∀ hp : Projection p, FullCut (1-p) → CopiesAvailable (F ∘ cornerMap hp) T u

def OrthogonalCost (F : sa M → ℝ) (u : ℝ) : Prop :=
  ∀ x y : sa M, x.val*y.val = 0 → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |defect F x y| ≤ 8*u

theorem side_in_corner (hp : Projection p) (l : p*x = x) (r : x*p = x) :
    cornerMap hp (crossPart x) = crossPart x := by
  apply corner_fixed
  change p*(x+star x) = _
  have t := congrArg star r
  rw [star_mul,hp.1] at t
  rw [mul_add,l,t]
  rfl

theorem side_corner_cost (hu : 0 ≤ u) (cp : SpareCopies F T u)
    (hp : Projection p) (spare : FullCut (1-p))
    (l : p*x = x) (r : x*p = x) (i : p*y = y) (j : y*p = y)
    (hx : x*x = 0) (hy : y*y = 0) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) :
    |defect (side F) x y| ≤ 256*u := by
  have t := copies_bound hu (cp p hp spare) _ _ (cross_unit hx a) (cross_unit hy b)
  simp only [defect,Function.comp_apply,map_add,side_in_corner hp l r,side_in_corner hp i j] at t
  rw [defect,side,cross_add]
  exact t

theorem sub_tile (hu : 0 ≤ u) (cp : SpareCopies F T u)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0) (spare : FullCut (1-(e+f))) :
    OnBall (tile F e f) (256*u) := by
  intro x y hx hy
  have z := reverse_zero he hf ef
  have l (v : M) : (e+f)*(e*v*f) = e*v*f := by
    rw [← mul_assoc,← mul_assoc,add_mul,he.2,z,add_zero]
  have r (v : M) : e*v*f*(e+f) = e*v*f := by rw [mul_assoc,mul_add,z,hf.2,zero_add]
  have k (v : M) : e*v*f*(e*v*f) = 0 := by
    rw [mul_assoc,← mul_assoc f,← mul_assoc f,z,zero_mul,zero_mul,mul_zero]
  unfold defect tile
  rw [mul_add,add_mul]
  exact side_corner_cost hu cp (add_cut he hf ef) spare (l x) (r x) (l y) (r y)
    (k x) (k y) (tile_unit he hf hx) (tile_unit he hf hy)

theorem split_tile (hu : 0 ≤ u) (cp : SpareCopies F T u)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0) (spare : FullCut (1-(e+f)))
    (w : Halves f c d) (hx : ‖x‖ ≤ 1) :
    |tile F e f x - tile F e c x - tile F e d x| ≤ 256*u := by
  have t := sub_tile hu cp he hf ef spare (x*c) (x*d)
    ((norm_cut w.left x).trans hx) ((norm_cut w.right x).trans hx)
  rw [defect,← mul_add,w.total,tile,tile,tile,← mul_assoc,← mul_assoc e x,
    ← mul_assoc e x d,mul_assoc _ f f,hf.2,mul_assoc _ c f,w.sub,mul_assoc _ d f,w.swap.sub] at t
  exact t

theorem merge_tile (hu : 0 ≤ u) (cp : SpareCopies F T u)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0) (spare : FullCut (1-(e+f)))
    (w : Halves e a b) (hx : ‖x‖ ≤ 1) :
    |tile F e f x - tile F a f x - tile F b f x| ≤ 256*u := by
  have t := sub_tile hu cp he hf ef spare (a*x) (b*x)
    ((cut_norm w.left x).trans hx) ((cut_norm w.right x).trans hx)
  have l : e*a = a := by rw [← w.total,add_mul,w.left.2,w.swap.zero,add_zero]
  have r : e*b = b := by rw [← w.total,add_mul,w.right.2,w.zero,zero_add]
  simp only [defect,tile,← add_mul,w.total,← mul_assoc,he.2,l,r] at t
  exact t

theorem reducing_orthogonal (hf : Projection f) (ef : e*f = 0) (w : Halves e a b)
    (red : a*(x*f*star (x*f)) = x*f*star (x*f)*a) :
    (crossPart (a*x*f)).val * (crossPart (b*x*f)).val = 0 := by
  have i := reverse_zero w.right hf (w.swap.disjoint ef)
  have j := w.disjoint ef
  have l : a*x*f*(b*x*f) = 0 := by
    rw [mul_assoc,← mul_assoc f,← mul_assoc f,i,zero_mul,zero_mul,mul_zero]
  have r : b*x*f*(a*x*f) = 0 := by
    rw [mul_assoc,← mul_assoc f,← mul_assoc f,reverse_zero w.left hf j,zero_mul,zero_mul,mul_zero]
  have k : star (a*x*f)*(b*x*f) = 0 := by
    rw [mul_assoc a,star_mul,w.left.1,mul_assoc,← mul_assoc a,← mul_assoc a,w.zero,
      zero_mul,zero_mul,mul_zero]
  have m : a*x*f*star (b*x*f) = 0 := by
    rw [mul_assoc a,mul_assoc b,star_mul,w.right.1,← mul_assoc,mul_assoc a,red,
      mul_assoc _ a,w.zero,mul_zero]
  have t := congrArg star r
  rw [star_mul,star_zero] at t
  change (a*x*f+star (a*x*f))*(b*x*f+star (b*x*f)) = 0
  rw [add_mul,mul_add,mul_add,l,m,k,t,add_zero,add_zero]

theorem half_spare (w : Halves e a b) (total : e+f = 1) : FullCut (1-(a+f)) := by
  rw [show 1-(a+f) = b by rw [← total,← w.total]; abel]
  exact w.fullRight

theorem column_cost (hu : 0 ≤ u) (cp : SpareCopies F T u)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0) (total : e+f = 1)
    (v : Halves f c d) : OnBall (tile F e c) (256*u) := by
  have h := v.disjoint (reverse_zero he hf ef)
  apply sub_tile hu cp he v.left (reverse_zero v.left he h)
  rw [add_comm e]
  exact half_spare v ((add_comm f e).trans total)

theorem orthogonal_tile (oa : OrthogonalCost F u)
    (hf : Projection f) (ef : e*f = 0) (w : Halves e a b)
    (red : a*(x*f*star (x*f)) = x*f*star (x*f)*a) (hx : ‖x‖ ≤ 1) :
    |tile F e f x - tile F a f x - tile F b f x| ≤ 8*u := by
  have k {p q : M} (v : Halves e p q) : ‖crossPart (p*x*f)‖ ≤ 1 := by
    apply cross_unit _ (tile_unit v.left hf hx)
    rw [mul_assoc,← mul_assoc f,← mul_assoc f,reverse_zero v.left hf (v.disjoint ef),
      zero_mul,zero_mul,mul_zero]
  have t := oa _ _ (reducing_orthogonal hf ef w red) (k w) (k w.swap)
  rw [defect,← cross_add,← add_mul,← add_mul,w.total] at t
  exact t

theorem two_columns (hu : 0 ≤ u) (cp : SpareCopies F T u) (oa : OrthogonalCost F u)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0) (total : e+f = 1)
    (red : ReducingHalves e) (v : Halves f c d) (hx : ‖x‖ ≤ 1) :
    |tile F e f x - tile F e c x - tile F e d x| ≤ (8+4*256)*u := by
  let z := e*x*f
  have l : e*z = z := by unfold z; rw [← mul_assoc,← mul_assoc,he.2]
  have r : z*f = z := by unfold z; rw [mul_assoc,hf.2]
  have hz := tile_unit he hf hx
  obtain ⟨a,b,w,h⟩ := red (z*star z) (IsSelfAdjoint.mul_star_self z) (by rw [← mul_assoc,l])
  have m {p q : M} (s : Halves f p q) :
      |tile F e p z - tile F a p z - tile F b p z| ≤ 256*u := by
    apply merge_tile hu cp he s.left (reverse_zero s.left he (s.disjoint (reverse_zero he hf ef)))
      _ w hz
    rw [add_comm e]
    exact half_spare s ((add_comm f e).trans total)
  have i := m v
  have j := m v.swap
  have g := split_tile hu cp w.left hf (w.disjoint ef) (half_spare w total) v hz
  have k := split_tile hu cp w.right hf (w.swap.disjoint ef) (half_spare w.swap total) v hz
  have t := orthogonal_tile oa hf ef w (x:=z) (by rw [r]; exact h) hz
  have eq {p q : M} (s : Halves f p q) : tile F e p z = tile F e p x := by
    have u' : f*p = p := by rw [← s.total,add_mul,s.left.2,s.swap.zero,add_zero]
    rw [tile,l,tile,show z*p = e*x*p by unfold z; rw [mul_assoc,u']]
  rw [eq v] at i
  rw [eq v.swap] at j
  rw [show tile F e f z = tile F e f x by rw [tile,l,r]; rfl] at t
  simp only [abs_le] at i j g k t ⊢
  constructor <;> linarith

theorem proper_tile (hu : 0 ≤ u) (h : Homog F) (cp : SpareCopies F T u)
    (oa : OrthogonalCost F u) (he : Projection e) (hf : Projection f)
    (ef : e*f = 0) (total : e+f = 1) (red : ReducingHalves e) (v : Halves f c d) :
    MaxBound (tile F e f) (2^20*u) := by
  apply rescale (tile_homog h e f)
  apply rectangle (![tile F e c,tile F e d] : Fin 2 → M → ℝ) hu (by decide)
  · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    apply ball_growth
    · intro t z
      simp only [tile_homog h _ _ t,mul_sub,mul_add]
    · intro x hx
      rw [← sub_sub]
      exact (two_columns hu cp oa he hf ef total red v hx).trans (by linarith)
  · intro i
    fin_cases i
    · exact column_cost hu cp he hf ef total v
    · exact column_cost hu cp he hf ef total v.swap

def BelowCopy (p e : M) : Prop :=
  ∃ v : M, star v*v = p ∧ e*v = v

def RightSupports (M : Type*) [CStarAlgebra M] : Prop :=
  ∀ e t x : M, Projection e → Projection t → e*x = x → x*t = x →
    ∃ p, Projection p ∧ x*p = x ∧ t*p = p ∧ BelowCopy p e

structure JointCut (e p q : M) : Prop where
  first : Projection p
  second : Projection q
  ep : e*p = 0
  eq : e*q = 0
  pq : p*q = 0
  smallFirst : BelowCopy p e
  smallSecond : BelowCopy q e

theorem support_pair (rs : RightSupports M) (he : Projection e)
    (a : e*x = x) (b : e*y = y) (c : x*e = 0) (d : y*e = 0) :
    ∃ p q, JointCut e p q ∧ x*(p+q) = x ∧ y*(p+q) = y := by
  obtain ⟨p,hp,l,k,i⟩ := rs e (1-e) x he (cut_compl he) a
    (by rw [mul_sub,mul_one,c,sub_zero])
  have ep : e*p = 0 := by rw [sub_mul,one_mul] at k; exact sub_eq_self.mp k
  have pe := reverse_zero he hp ep
  obtain ⟨q,hq,m,t,j⟩ := rs e (1-(e+p)) (y-y*p) he (cut_compl (add_cut he hp ep))
    (by rw [mul_sub,← mul_assoc,b])
    (by simp only [mul_sub,mul_one,mul_add,sub_mul,mul_assoc,pe,hp.2,d,mul_zero,
          sub_zero,sub_self,add_zero])
  have eq : e*q = 0 := by
    have z := congrArg (fun v => e*v) t
    change e*((1-(e+p))*q) = e*q at z
    rw [← mul_assoc,mul_sub,mul_one,mul_add,he.2,ep,add_zero,sub_self,zero_mul] at z
    exact z.symm
  have pq : p*q = 0 := by
    rw [sub_mul,one_mul,add_mul,eq,zero_add] at t
    exact sub_eq_self.mp t
  refine ⟨p,q,⟨hp,hq,ep,eq,pq,i,j⟩,?_,?_⟩
  · have z : x*q = 0 := by rw [← l,mul_assoc,pq,mul_zero]
    rw [mul_add,l,z,add_zero]
  · rw [sub_mul,mul_assoc,pq,mul_zero,sub_zero] at m
    rw [mul_add,m]
    abel

def reflectSA (he : Projection e) (x : sa M) : sa M :=
  ⟨turn he x.val,(show IsSelfAdjoint x.val from x.property).map _⟩

theorem reflect_side (he : Projection e) (a : e*x = x) (c : x*e = 0) :
    reflectSA he (crossPart x) = -crossPart x := Subtype.ext (turn_cross he a c)

def Compared (s t u : ℝ) : Prop :=
  ∃ a b common : ℝ, CornerTest a common u ∧ CornerTest b common u ∧
    |a-s/4| ≤ 8*u ∧ |b-t/4| ≤ 8*u

def LocalCorners (F : sa M → ℝ) (u : ℝ) (e : M) : Prop :=
  ∀ p q : M, JointCut e p q → ∀ he : Projection e, ∀ z w : sa M,
    (e+(p+q))*z.val = z.val → (e+(p+q))*w.val = w.val →
    ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
    Compared (defect F z w) (defect F (reflectSA he z) (reflectSA he w)) u ∨
      |defect F z w| ≤ 8*u

theorem small_row (hu : 0 ≤ u) (h : Homog F) (rs : RightSupports M)
    (he : Projection e) (lc : LocalCorners F u e) : RowBound F u e := by
  intro x y a b c d hx hy
  obtain ⟨p,q,w,l,r⟩ := support_pair rs he a b c d
  have hpq := add_cut w.first w.second w.pq
  have z : e*(p+q) = 0 := by rw [mul_add,w.ep,w.eq,add_zero]
  have inside (v : M) (i : e*v = v) (j : v*(p+q) = v) :
      (e+(p+q))*(crossPart v).val = (crossPart v).val := by
    have k := congrArg star j
    rw [star_mul,hpq.1] at k
    have m : (p+q)*v = 0 := by rw [← i,← mul_assoc,reverse_zero he hpq z,zero_mul]
    have t : e*star v = 0 := by rw [← k,← mul_assoc,z,zero_mul]
    change (e+(p+q))*(v+star v) = v+star v
    rw [add_mul,mul_add,mul_add,i,t,m,k,zero_add,add_zero]
  have T := lc p q w he _ _ (inside x a l) (inside y b r)
    (cross_unit (cross_zero a c) hx) (cross_unit (cross_zero b d) hy)
  rw [defect,side,side,side,cross_add]
  change |defect F (crossPart x) (crossPart y)| ≤ _
  rcases T with ⟨s,t,m,i,j,g,k⟩ | low
  · have v := copy_defect (corner_bound i) (corner_bound j) g k
    rw [reflect_side he a c,reflect_side he b d] at v
    have odd (z w : sa M) : defect F (-z) (-w) = -defect F z w := by
      rw [defect,defect,← neg_add,homog_neg h,homog_neg h,homog_neg h]
      ring
    rw [odd] at v
    exact (row_flip v).trans (by linarith)
  · exact low.trans (by linarith)

theorem finite_rectangle {μ : M → ℝ} {r : ℕ → M} {n : ℕ}
    (hu : 0 ≤ u) (h : Homog F) (fit : ReflectionFit μ F u) (rs : RightSupports M)
    (he : Projection e) (hf : Projection f) (ef : e*f = 0)
    (w : RowCuts e n r) (lc : ∀ i < n, LocalCorners F u (r i))
    (l : e*x = x) (s : x*f = x) (k : e*y = y) (t : y*f = y) :
    |defect (side F) x y| ≤ 2^20*u * max ‖x‖ ‖y‖ :=
  tile_restrict (finite_tile hu h fit he hf ef w
    (fun i hi => small_row hu h rs (w.proj i hi) (lc i hi))) l s k t

theorem proper_rectangle (hu : 0 ≤ u) (h : Homog F) (cp : SpareCopies F T u)
    (oa : OrthogonalCost F u) (he : Projection e) (hf : Projection f)
    (ef : e*f = 0) (total : e+f = 1) (red : ReducingHalves e) (v : Halves f c d)
    (l : e*x = x) (s : x*f = x) (k : e*y = y) (t : y*f = y) :
    |defect (side F) x y| ≤ 2^20*u * max ‖x‖ ‖y‖ :=
  tile_restrict (proper_tile hu h cp oa he hf ef total red v) l s k t

def link (v : ℕ → M) (i j : ℕ) := v i * star (v j)

theorem link_star (v : ℕ → M) (i j : ℕ) : star (link v i j) = link v j i := by
  rw [link,star_mul,star_star,link]

structure FrameCuts (p : M) (n : ℕ) (v : ℕ → M) : Prop where
  base : Projection p
  initial : ∀ i < n, star (v i)*v i = p
  separate : ∀ i < n, ∀ j < n, i ≠ j → star (v i)*v j = 0

variable {n : ℕ} {v : ℕ → M}

theorem FrameCuts.source (w : FrameCuts p n v) {i : ℕ} (hi : i < n) : v i*p = v i := by
  have z : star (v i*p-v i)*(v i*p-v i) = 0 := by
    rw [star_sub,star_mul,w.base.1,sub_mul,mul_sub,mul_sub,← mul_assoc _ (v i) p,
      mul_assoc p (star (v i)),w.initial i hi,w.base.2,w.base.2,← mul_assoc,
      w.initial i hi,w.base.2,sub_self]
  have t := CStarRing.norm_star_mul_self (x:=v i*p-v i)
  rw [z,norm_zero] at t
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem FrameCuts.product (w : FrameCuts p n v) (i j k l : ℕ)
    (hi : i < n) (hj : j < n) (hk : k < n) :
    link v i j * link v k l = if j = k then link v i l else 0 := by
  unfold link
  rw [← mul_assoc,mul_assoc (v i)]
  split
  · next h => subst k; rw [w.initial j hj,w.source hi]
  · next h => rw [w.separate j hj k hk h,mul_zero,zero_mul]

theorem FrameCuts.rows (w : FrameCuts p n v) (count : n ≤ 32)
    (total : ∑ i ∈ range n, link v i i = e) : RowCuts e n (fun i => link v i i) := by
  refine ⟨count,fun i hi => ⟨link_star v i i,?_⟩,fun i hi j hj h => ?_,total⟩
  · rw [w.product i i i i hi hi hi,if_pos rfl]
  · rw [w.product i i j j hi hi hj,if_neg h]

theorem full_frame {r : ℕ → M} (w : RowCuts e n r) (full : ∀ i < n, FullCut (r i)) :
    ∃ v : ℕ → M, FrameCuts (1:M) n v ∧ ∀ i < n, link v i i = r i := by
  have ex (i : ℕ) : ∃ z : M, i < n → star z*z = 1 ∧ z*star z = r i := by
    by_cases hi : i < n
    · obtain ⟨z,h⟩ := full i hi
      exact ⟨z,fun _ => h⟩
    · exact ⟨0,fun t => (hi t).elim⟩
  choose v hv using ex
  refine ⟨v,⟨⟨IsSelfAdjoint.one _,one_mul _⟩,fun i hi => (hv i hi).1,?_⟩,
    fun i hi => (hv i hi).2⟩
  intro i hi j hj h
  have a : star (v i)*r i = star (v i) := by
    rw [← (hv i hi).2,← mul_assoc,(hv i hi).1,one_mul]
  have b : r j*v j = v j := by rw [← (hv j hj).2,mul_assoc,(hv j hj).1,mul_one]
  rw [← a,← b,mul_assoc,← mul_assoc (r i),w.ortho i hi j hj h,zero_mul,mul_zero]

end EMG.Operator
