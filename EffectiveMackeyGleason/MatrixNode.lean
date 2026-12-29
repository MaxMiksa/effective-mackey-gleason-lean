import EffectiveMackeyGleason.MatrixCut
import EffectiveMackeyGleason.Moments
import EffectiveMackeyGleason.Tree

noncomputable section
namespace EMG.MatrixCut
open Flat Balanced Matrix Finset Compression

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {s : Finset ℕ} {w : ℕ → ℝ}

omit [Nonempty I] in
theorem rotated {U : Mat I} (_hu : U * Uᴴ = 1) {p : Mat I} (hp : p.IsHermitian) :
    (rotate U p).IsHermitian := by
  show (U * p * Uᴴ)ᴴ = U * p * Uᴴ
  rw [conjTranspose_mul,conjTranspose_mul,hp.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- One unitary and one floor-half coordinate cut for the entire table.
The first estimate is stronger than the regularized selection threshold. -/
theorem realize (p : ℕ → Mat I) (n : 2 ≤ Fintype.card I)
    (sa : ∀ k, (p k).IsHermitian) (pr : ∀ k ∈ s, p k*p k = p k)
    (hw : ∀ k ∈ s, 0 ≤ w k) (W : ∑ k ∈ s, w k ≤ 8) :
    ∃ (U : Mat I) (c : I → Bool) (hu : U * Uᴴ = 1) (q : Ledger.Node),
      size c = Fintype.card I / 2 ∧ (∀ b, 1/3 ≤ cutWeight c b ∧ cutWeight c b ≤ 2/3) ∧
      q.table = s ∧ q.w = w ∧ q.r = (fun k => matrixMean (p k)) ∧
      q.d = (fun k => cutEnergy (rotate U (p k)) c) ∧
      q.D = (fun k => spectralMesh (rotated hu (sa k)) c (2^256)) := by
  let r := fun k => matrixMean (p k)
  let a := fun k => w k / (h (r k)+rho)
  have ha : ∀ k ∈ s, 0 ≤ a k := fun k hk =>
    div_nonneg (hw k hk) (add_nonneg (h_nonneg _) rho_pos.le)
  obtain ⟨U,c,hu,hc,bal,cap⟩ := common p n ha (fun k _ => sa k) pr
  let d := fun k => cutEnergy (rotate U (p k)) c
  let t := fun k => rotated hu (sa k)
  have law (k) (hk : k ∈ s) : MomentLaw (r k) (d k) (spectralVariance (t k) c)
      (spectralMoment (t k) c) := by
    obtain ⟨_,id,eq⟩ := rotate_projection hu (sa k) (pr k hk)
    have b := matrix_momentLaw (t k) id c (fun j => (bal j).1)
    rw [eq] at b
    exact b
  have mesh (k) : spectralMesh (t k) c (2^256) ≤ spectralMoment (t k) c + 1/Compression.grid := by
    simpa only [Compression.grid,Nat.cast_pow,Nat.cast_ofNat] using
      matrix_mesh (t k) c (by positivity : 0 < (2:ℕ)^256)
  let q : Ledger.Node :=
    { table := s, w := w, r := r, d := d
      V := fun k => spectralVariance (t k) c
      M := fun k => spectralMoment (t k) c
      D := fun k => spectralMesh (t k) c (2^256)
      nonneg := hw, weight := W
      prob := fun k hk => matrixMean_range (sa k) (pr k hk)
      law := law, mesh := fun k _ => mesh k
      averaging := by
        intro _
        let C := ∑ k ∈ s, a k * d k
        let S := ∑ k ∈ s, a k * (r k * (1 - r k))
        have cmp : S ≤ 12 * C := cap
        have pos : 0 ≤ C := sum_nonneg fun k hk =>
          mul_nonneg (ha k hk) (cutEnergy_nonneg _ _)
        change ∃ x y : ℝ, 2*(S-8*rho) ≤ x ∧ x ≤ 16*y+rho ∧ y ≤ 4*C
        exact ⟨2*S,4*C,by linarith [rho_pos],by linarith [rho_pos],le_rfl⟩ }
  exact ⟨U,c,hu,q,hc,bal,rfl,rfl,rfl,rfl,rfl⟩

theorem matrix_compression (p : ℕ → Mat I) (n : 2 ≤ Fintype.card I)
    (sa : ∀ k, (p k).IsHermitian) (pr : ∀ k ∈ s, p k*p k = p k)
    (hw : ∀ k ∈ s, 0 ≤ w k) (W : ∑ k ∈ s, w k ≤ 8) :
    ∃ (U : Mat I) (c : I → Bool) (hu : U * Uᴴ = 1),
      size c = Fintype.card I / 2 ∧ (∀ b, 1/3 ≤ cutWeight c b ∧ cutWeight c b ≤ 2/3) ∧
      (∑ k ∈ s, w k * spectralMesh (rotated hu (sa k)) c (2^256)) ≤
        (1-gamma) * (∑ k ∈ s, w k * h (matrixMean (p k))) + 64*rho + 8/Compression.grid := by
  obtain ⟨U,c,hu,q,hc,b,es,ew,er,_,eD⟩ := realize p n sa pr hw W
  have l := Ledger.node_decay q
  rw [Ledger.after,Ledger.before,es,ew,er,eD] at l
  exact ⟨U,c,hu,hc,b,l⟩

end EMG.MatrixCut
