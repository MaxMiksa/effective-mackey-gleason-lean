import EffectiveMackeyGleason.SharpMain
import EffectiveMackeyGleason.SharpCapacity
import EffectiveMackeyGleason.Jordan

noncomputable section
namespace EMG.Sharp
open Case
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Spectrum X}
    {g F : X → ℝ} {B ε : ℝ} {T : Set X}

theorem strict_linearization (expand : SharpCapacity.Expanders)
    (h : SharpCapacity.Transport X) :
    ∃ k : ℝ, k < 16.38710 ∧ Kzero X k :=
  ⟨SharpCapacity.kappa,SharpCapacity.kappa_bounds.2,SharpCapacity.linearization expand h⟩

theorem jordan (i : Case) (s : RegularGraph.MSS) (d : Data S g B ε)
    (A : Band S) (h : Bands (realVersion i) A.spec (fun p => g p.val) B ε)
    (fixed : ∀ q : A.V, A.retr q.val = q)
    (c : ℝ) (hc : 0 ≤ c)
    (cover : Jordan.AlbertCover g F T V (41*ε) (c*ε) ((bill (realVersion i)).full*ε))
    (proj : X →L[ℝ] X) (im : ∀ p, S.proj p → proj p ∈ T)
    (sum : ∀ p, S.proj p → |g p - (g (part A p) + g (proj p))| ≤ ε) :
    ∃ L : X →L[ℝ] ℝ, Fits S g L
      (Jordan.jordanCost (bill (realVersion i)).global (bill (realVersion i)).full c * ε) := by
  obtain ⟨⟨a,k,_⟩,_⟩ := theorem_of_bands _ s (restrict A d) h
  let U : Set X := Set.range (fun p : {p // A.spec.proj p} => p.val.val)
  have l : Jordan.Fits g U ((bill (realVersion i)).global*ε) (a.comp A.retr) := by
    intro p hp
    obtain ⟨⟨q,hq⟩,rfl⟩ := hp
    change |g q.val-a (A.retr q.val)| ≤ _
    rw [fixed q]
    exact k _ hq
  have hr : 0 ≤ (bill (realVersion i)).full := by cases i <;> norm_num [realVersion,bill]
  exact Jordan.reduction (S:=U) (P:={p | S.proj p}) (A.V.subtypeL.comp A.retr) proj
    (fun p hp => ⟨⟨_,A.image p hp⟩,rfl⟩) im sum ⟨_,l⟩ cover d.error_nonneg hc hr

theorem jordan_unrestricted (s : RegularGraph.MSS) (d : Data S g B ε)
    (A : Band S) (h : Bands realFree A.spec (fun p => g p.val) B ε)
    (fixed : ∀ q : A.V, A.retr q.val = q)
    (cover : Jordan.AlbertCover g F T V (41*ε) (3177*ε) (21173*ε))
    (proj : X →L[ℝ] X) (im : ∀ p, S.proj p → proj p ∈ T)
    (sum : ∀ p, S.proj p → |g p - (g (part A p) + g (proj p))| ≤ ε) :
    ∃ L : X →L[ℝ] ℝ, Fits S g L (9581240*ε) := by
  have k := jordan complexFree s d A h fixed 3177 (by norm_num) cover proj im sum
  norm_num [Jordan.jordanCost,Jordan.exceptionalCost,bill,realVersion] at k
  exact k

theorem jordan_borel (s : RegularGraph.MSS) (d : Data S g B ε)
    (A : Band S) (h : Bands realBorel A.spec (fun p => g p.val) B ε)
    (fixed : ∀ q : A.V, A.retr q.val = q)
    (cover : Jordan.AlbertCover g F T V (41*ε) (371*ε) (3019*ε))
    (proj : X →L[ℝ] X) (im : ∀ p, S.proj p → proj p ∈ T)
    (sum : ∀ p, S.proj p → |g p - (g (part A p) + g (proj p))| ≤ ε) :
    ∃ L : X →L[ℝ] ℝ, Fits S g L (781859*ε) := by
  have k := jordan complexBorel s d A h fixed 371 (by norm_num) cover proj im sum
  norm_num [Jordan.jordanCost,Jordan.exceptionalCost,bill,realVersion] at k
  exact k

end EMG.Sharp
