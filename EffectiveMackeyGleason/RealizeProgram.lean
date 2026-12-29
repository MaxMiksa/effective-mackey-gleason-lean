import EffectiveMackeyGleason.RealizeLaw
import EffectiveMackeyGleason.RealizeShift
import EffectiveMackeyGleason.RealizeDigits
import EffectiveMackeyGleason.RealizeCoordinates
import EffectiveMackeyGleason.BandElimination

noncomputable section
namespace EMG.Realize
open Finset Compression OddFit
open Cascade (Route Center Trials Program E A divisor)
open EffectiveMackeyGleason.FineMatrix
open scoped Matrix.L2OpNorm

variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Spectrum X} {b : Route} {ε z : ℝ} {μ : Space n → ℝ}

def scalarCenter [NeZero n] (R : Coordinates S n) (F : LocalFits μ ε (E b) A) :
    Center b (Cascade.Point S) where
  Y := Unit
  Z := ℝ
  ev _ := AlgHom.id ℝ ℝ
  separates _ _ h := h ()
  fee := fee F
  pos x h := fee_pos F x (h ())
  r i := matrixMean (R.forward i).val
  hr i _ := matrixMean_range (R.forward i).property.1 (R.forward i).property.2
  H j i := Cascade.shape b j (matrixMean (R.forward i).val)
  evalH _ _ _ := rfl

def PairApprox (μ : Space n → ℝ) (ε z : ℝ) :=
  ∀ (a : Trial n) (p : Point n), ∃ φ : Space n →L[ℝ] ℝ, ‖φ‖ ≤ z ∧
    |μ p.val - φ p.val| ≤ 290*ε ∧
    |μ (opposite a p).val - φ (opposite a p).val| ≤ 290*ε ∧
    ∀ m : ℕ, ∀ k : Fin m, |μ (child a p k).val - φ (child a p k).val| ≤ 290*ε

def OddApprox (b : Route) (μ : Space n → ℝ) (ε : ℝ) :=
  ∀ a : Trial n, ∃ L : Space n →L[ℝ] ℝ, ∀ p : Point n,
    |(μ p.val - μ (opposite a p).val)/2 - L p.val| ≤ E b * ε

theorem even_of_pair (pair : PairApprox μ ε z) {m : ℕ} (hm : 0 < m)
    (a : Trial n) (p : Point n) :
    |(μ p.val + μ (opposite a p).val)/2 -
      mean (fun k : Fin m => μ (child a p k).val)| ≤ A*ε + z/m := by
  obtain ⟨φ,t,h,g,v⟩ := pair a p
  have k := even_estimate hm p (opposite a p) (pinch_star p.property.1 a)
    (pinch_pair a p) (fun q => μ q.val) φ t h g (v m)
  rw [← mul_assoc,show (2:ℝ)*290 = A by norm_num [A]] at k
  exact k

variable (R : Coordinates S n)

def offspring (a : Trial n) (i : Cascade.Point S) {m : ℕ} (k : Fin m) : Cascade.Point S :=
  R.inverse (child a (R.forward i) k)

theorem next_mesh {m : ℕ} (hm : 0 < m) (a : Trial n) (i : Cascade.Point S) :
    ‖mean (fun k : Fin m => (offspring R a i k).val) -
      R.compression (symmetryUnit a) i.val‖ ≤ 1/(m:ℝ) := by
  have h := R.back.le_of_opNorm_le R.back_le
    (mean (fun k : Fin m => (child a (R.forward i) k).val) -
      compress (symmetryUnit a) (R.forward i).val)
  rw [one_mul,map_sub,mean,map_smul,map_sum] at h
  exact h.trans (child_mesh hm a (R.forward i))

def EvenApprox (μ : Space n → ℝ) (ε z : ℝ) :=
  ∀ m : ℕ, 0 < m → ∀ (a : Trial n) (p : Point n),
    |(μ p.val + μ (opposite a p).val)/2 -
      mean (fun k : Fin m => μ (child a p k).val)| ≤ A*ε + z/m

theorem program [NeZero n] (hn : divisor b + 1 ≤ n) (F : LocalFits μ ε (E b) A)
    {d : ℝ} (hd : F.d (full n) ≤ d) (he : 0 ≤ ε) (h0 : μ 0 = 0) (hz : 0 ≤ z)
    (odd : OddApprox b μ ε) (even : EvenApprox μ ε z) :
    Nonempty (Program (scalarCenter R F) (fun i => i.val)
      (fun i => μ (R.forward i).val) ε d) := by
  unfold OddApprox at odd
  choose L hL using odd
  let T := fun a => (L a).comp R.incl
  refine ⟨⟨Point n,comparison F he,?_,hd,∑ a, ‖T a‖,z,
    sum_nonneg (fun _ _ => norm_nonneg _),hz,fun _ _ => True,fun _ => trivial,?_,
    (normalizedTrace n).comp R.incl,fun _ => rfl,anchor μ,0,?_⟩⟩
  · change fee F (matrixMean (full n).val) = fee F 1
    rw [mean_full]
  · intro j _ m hm l _ _
    refine ⟨⟨Trial n,EffectiveMackeyGleason.FineMatrix.mass,fun a => (mass_pos a).le,mass_sum n,
      fun a i k => offspring R a i k,fun _ => trivial,?_,
      fun a => R.compression (symmetryUnit a),fun a => R.compression_norm _,
      fun a i => next_mesh R hm a i,
      fun a i => R.inverse (opposite a (R.forward i)),T,?_,?_,?_⟩⟩
    · intro i _ _
      change Cascade.Law b j m EffectiveMackeyGleason.FineMatrix.mass (matrixMean (R.forward i).val)
        (fun a => mean (fun k : Fin m =>
          Cascade.shape b (j+1) (matrixMean (R.forward (offspring R a i k)).val)))
      simp only [offspring,Coordinates.forward_inverse]
      exact trial_law b hn j m (R.forward i)
    · intro a
      exact single_le_sum (f := fun a => ‖T a‖) (fun _ _ => norm_nonneg _) (mem_univ a)
    · intro a i
      rw [Coordinates.forward_inverse]
      exact hL a (R.forward i)
    · intro a i
      simp only [Function.comp_def,offspring,Coordinates.forward_inverse]
      exact even m hm a (R.forward i)
  · intro l _ i _
    obtain ⟨β,s,t⟩ := terminal_digits F he h0 (R.forward i)
    exact ⟨μ (R.forward i).val,0,β,by simpa using he,
      by simp [he],s,t⟩

def Cuts (b : Route) (μ : Space n → ℝ) (ε : ℝ) :=
  ∀ p q r : Point n, Split p q r → PhysicalCut p q r μ ε (E b) A

theorem odd_of_cuts (cuts : Cuts b μ ε) (ψ : Space n →L[ℝ] ℝ) :
    OddApprox b (shift μ ψ) ε := by
  intro a
  let p : Point n := ⟨cut a,cut_star a,cut_idempotent a⟩
  let C := cuts p (other p) (full n) (split_other p)
  refine ⟨adjust C.L ψ (flipAt p),?_⟩
  intro q
  have e : (opposite a q).val = flipAt p q.val := by
    rw [opposite_val]
    have h : 1-(p.val+p.val) = EffectiveMackeyGleason.Matching.symmetry a.1 a.2 := by
      change 1-(cut a+cut a) = _
      rw [cut,← add_smul,add_halves,one_smul,sub_sub_cancel]
    change _ = (1-(p.val+p.val))*q.val*(1-(p.val+p.val))
    rw [h]
  rw [e]
  have h : Inside (full n) q.val := ⟨q.property.1,q.property.2,one_mul _⟩
  apply shift_odd
  rw [← C.action q.val h]
  exact C.odd q.val h

theorem pair_shift (pair : PairApprox μ ε z) (ψ : Space n →L[ℝ] ℝ) :
    PairApprox (shift μ ψ) ε (z+‖ψ‖) := by
  intro a p
  obtain ⟨φ,t,h,g,v⟩ := pair a p
  refine ⟨φ-ψ,(norm_sub_le φ ψ).trans (add_le_add t le_rfl),?_,?_,?_⟩
  · simpa [shift] using h
  · simpa [shift] using g
  · intro m k
    simpa [shift] using v m k

theorem even_shift (even : EvenApprox μ ε z) (ψ : Space n →L[ℝ] ℝ) :
    EvenApprox (shift μ ψ) ε (z+‖ψ‖) := by
  intro m hm a p
  have t := even_estimate hm p (opposite a p) (pinch_star p.property.1 a)
    (pinch_pair a p) (fun q => ψ q.val) ψ (δ := 0) le_rfl
    (by simp) (by simp) (by intro k; simp)
  have e := even m hm a p
  change |(ψ p.val + ψ (opposite a p).val)/2 -
    mean (fun k : Fin m => ψ (child a p k).val)| ≤ 2*0 + ‖ψ‖/m at t
  simp only [shift,mean,sum_sub_distrib,smul_sub,add_div] at e t ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp e).1,(abs_le.mp t).2],
    by linarith only [(abs_le.mp e).2,(abs_le.mp t).1]⟩

theorem realization {g : X → ℝ} {B : ℝ} (data : Data S g B ε)
    (hn : divisor b + 1 ≤ n)
    (add : Additive (g ∘ R.back) ε)
    (cuts : Cuts b (g ∘ R.back) ε)
    (ex : Exchange (g ∘ R.back) ε (E b))
    (even : EvenApprox (g ∘ R.back) ε z) (hz : 0 ≤ z) :
    Cascade.Realization b S g ε := by
  letI : NeZero n := ⟨by omega⟩
  have bd (p : Point n) : |(g ∘ R.back) p.val| ≤ B :=
    data.bound _ (R.inverse p).property
  obtain ⟨ψ,⟨F⟩⟩ := centered_fits bd add cuts ex
  intro d φ h
  have hd : F.d (full n) ≤ d := by
    apply CornerPrice.uniform_lower (F.best (full n)) (ψ := φ.comp R.back - ψ)
    intro x hx
    let p : Point n := ⟨x,hx.1,hx.2.1⟩
    have e : |g (R.back x) - φ (R.back x)| ≤ d := h _ (R.inverse p).property
    simpa [shift] using e
  have h0 : shift (g ∘ R.back) ψ 0 = 0 := by simp [shift,data.zero]
  have P := program R hn F hd data.error_nonneg h0 (add_nonneg hz (norm_nonneg ψ))
    (odd_of_cuts cuts ψ) (even_shift even ψ)
  refine ⟨ψ.comp R.incl,scalarCenter R F,?_⟩
  simpa only [Coordinates.forward,shift,Function.comp_apply,R.left,
    ContinuousLinearMap.comp_apply] using P

end EMG.Realize
