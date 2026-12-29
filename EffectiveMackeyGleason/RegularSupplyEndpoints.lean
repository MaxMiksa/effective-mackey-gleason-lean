import EffectiveMackeyGleason.RegularSupplyBoolean
import EffectiveMackeyGleason.SharpEndpoints

/-! Projection estimates with the graph family supplied by the bipartite construction. -/

noncomputable section
namespace EMG.Sharp.Supplied

open Case

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Spectrum X}
    {g F : X → ℝ} {B ε : ℝ} {T : Set X}

theorem abelian (d : Data S g B ε) (h : Fields.Refinable S)
    (s : Charges.OrthogonalSums S) :
    ∃ φ : X →L[ℝ] ℝ, Fits S g φ (41*ε) :=
  Sharp.abelian d h s RegularGraph.mss

theorem theorem_of_bands (i : Case) (d : Data S g B ε) (h : Bands i S g B ε) :
    Conclusion S g B ε (bill i).global (bill i).spectral :=
  Sharp.theorem_of_bands i RegularGraph.mss d h

theorem complex_unrestricted (d : Data S g B ε) (h : Bands complexFree S g B ε) :
    Conclusion S g B ε 6763322 54106576 :=
  theorem_of_bands complexFree d h

theorem complex_borel (d : Data S g B ε) (h : Bands complexBorel S g B ε) :
    Conclusion S g B ε 626509 5012072 :=
  theorem_of_bands complexBorel d h

theorem real_unrestricted (d : Data S g B ε) (h : Bands realFree S g B ε) :
    Conclusion S g B ε 9351430 74811440 :=
  theorem_of_bands realFree d h

theorem real_borel (d : Data S g B ε) (h : Bands realBorel S g B ε) :
    Conclusion S g B ε 752253 6018024 :=
  theorem_of_bands realBorel d h

theorem jordan (i : Case) (d : Data S g B ε)
    (A : Band S) (h : Bands (realVersion i) A.spec (fun p => g p.val) B ε)
    (fixed : ∀ q : A.V, A.retr q.val = q)
    (c : ℝ) (hc : 0 ≤ c)
    (cover : Jordan.AlbertCover g F T V (41*ε) (c*ε) ((bill (realVersion i)).full*ε))
    (proj : X →L[ℝ] X) (im : ∀ p, S.proj p → proj p ∈ T)
    (sum : ∀ p, S.proj p → |g p - (g (part A p) + g (proj p))| ≤ ε) :
    ∃ L : X →L[ℝ] ℝ, Fits S g L
      (Jordan.jordanCost (bill (realVersion i)).global (bill (realVersion i)).full c * ε) :=
  Sharp.jordan i RegularGraph.mss d A h fixed c hc cover proj im sum

theorem jordan_unrestricted (d : Data S g B ε)
    (A : Band S) (h : Bands realFree A.spec (fun p => g p.val) B ε)
    (fixed : ∀ q : A.V, A.retr q.val = q)
    (cover : Jordan.AlbertCover g F T V (41*ε) (3177*ε) (21173*ε))
    (proj : X →L[ℝ] X) (im : ∀ p, S.proj p → proj p ∈ T)
    (sum : ∀ p, S.proj p → |g p - (g (part A p) + g (proj p))| ≤ ε) :
    ∃ L : X →L[ℝ] ℝ, Fits S g L (9581240*ε) :=
  Sharp.jordan_unrestricted RegularGraph.mss d A h fixed cover proj im sum

theorem jordan_borel (d : Data S g B ε)
    (A : Band S) (h : Bands realBorel A.spec (fun p => g p.val) B ε)
    (fixed : ∀ q : A.V, A.retr q.val = q)
    (cover : Jordan.AlbertCover g F T V (41*ε) (371*ε) (3019*ε))
    (proj : X →L[ℝ] X) (im : ∀ p, S.proj p → proj p ∈ T)
    (sum : ∀ p, S.proj p → |g p - (g (part A p) + g (proj p))| ≤ ε) :
    ∃ L : X →L[ℝ] ℝ, Fits S g L (781859*ε) :=
  Sharp.jordan_borel RegularGraph.mss d A h fixed cover proj im sum

end EMG.Sharp.Supplied
