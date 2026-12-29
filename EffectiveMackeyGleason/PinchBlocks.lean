import EffectiveMackeyGleason.RealizeShift

noncomputable section
namespace EMG.Realize
open scoped Matrix.L2OpNorm

variable {n : ℕ} {p q r : Point n} {x : Space n}

/-- Projections supported on the whole corner and diagonal across the cut. -/
def BlockPoint (p r : Point n) (x : Space n) :=
  Inside r x ∧ p.val * x = x * p.val

def blockPart (p : Point n) : Space n →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => p.val * x
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun _ _ => by rw [mul_smul_comm]; rfl }

theorem block_inside (hx : Inside r x) (h : p.val * x = x * p.val) :
    Inside p (blockPart p x) := by
  change Inside p (p.val * x)
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.conjTranspose (p.val * x) = _
    rw [Matrix.conjTranspose_mul, hx.1.eq, p.property.1.eq, h]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc p.val x, ← h, ← Matrix.mul_assoc,
      p.property.2, Matrix.mul_assoc, hx.2.1]
  · rw [← Matrix.mul_assoc, p.property.2]

theorem block_other (s : Split p q r) (hx : BlockPoint p r x) :
    q.val * x = x * q.val := by
  have hq : q.val = r.val - p.val := by rw [← s.2, add_sub_cancel_left]
  rw [hq, sub_mul, mul_sub, hx.1.2.2, inside_right hx.1, hx.2]

theorem block_recover (s : Split p q r) (hx : BlockPoint p r x) :
    blockPart p x + blockPart q x = x := by
  change p.val * x + q.val * x = x
  rw [← add_mul, s.2, hx.1.2.2]

def blockPieces {μ : Space n → ℝ} {ε η : ℝ} (add : Additive μ ε) (hε : ε ≤ η)
    (s : Split p q r) :
    CornerPrice.Pieces (Inside p) (Inside q) (BlockPoint p r) μ η where
  l := blockPart p
  r := blockPart q
  left _ hx := block_inside hx.1 hx.2
  right _ hx := block_inside hx.1 (block_other s hx)
  merge x hx := by
    have h := (join_inside add s _ (block_inside hx.1 hx.2)
      _ (block_inside hx.1 (block_other s hx))).2
    rw [block_recover s hx] at h
    exact h.trans hε

theorem split_absorb (s : Split p q r) : r.val * p.val = p.val ∧ p.val * r.val = p.val := by
  rw [← s.2, add_mul, mul_add, s.1, orth_rev s.1, p.property.2, add_zero]
  exact ⟨rfl, rfl⟩


theorem flip_supported (s : Split p q r) (hx : Inside r x) : Inside r (flipAt p x) := by
  let t := 1 - (p.val + p.val)
  have ht : t * t = 1 := by unfold t; noncomm_ring [p.property.2]
  have hr : r.val * t = t * r.val := by
    unfold t
    rw [mul_sub, sub_mul, mul_add, add_mul, (split_absorb s).1, (split_absorb s).2,
      mul_one, one_mul]
  change Inside r (t * x * t)
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.IsHermitian, t, p.property.1.eq, hx.1.eq, Matrix.mul_assoc]
  · simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (t * x) t t, ht, mul_one, Matrix.mul_assoc t x x, hx.2.1]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hr, Matrix.mul_assoc t r.val x, hx.2.2]

def blockMean (p : Point n) : Space n →L[ℝ] Space n :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ (Space n) + flipAt p)

theorem blockMean_apply (p : Point n) (x : Space n) :
    blockMean p x = (1/2 : ℝ) • (x + flipAt p x) := rfl

theorem blockMean_pair (p : Point n) (x : Space n) :
    blockMean p x + blockMean p x = x + flipAt p x := by
  rw [blockMean_apply, ← add_smul, add_halves, one_smul]

theorem blockMean_supported (s : Split p q r) (hx : Inside r x) :
    r.val * blockMean p x = blockMean p x := by
  rw [blockMean_apply, mul_smul_comm, mul_add, hx.2.2, (flip_supported s hx).2.2]

theorem blockMean_commutes (p : Point n) (x : Space n) :
    p.val * blockMean p x = blockMean p x * p.val := by
  rw [blockMean_apply, mul_smul_comm, smul_mul_assoc]
  congr 1
  let t := 1 - (p.val + p.val)
  have hl : p.val * t = -p.val := by
    unfold t
    rw [mul_sub, mul_one, mul_add, p.property.2]
    abel
  have hr : t * p.val = -p.val := by
    unfold t
    rw [sub_mul, one_mul, add_mul, p.property.2]
    abel
  change p.val * (x + t * x * t) = (x + t * x * t) * p.val
  rw [mul_add, add_mul, ← Matrix.mul_assoc p.val, ← Matrix.mul_assoc p.val, hl,
    Matrix.mul_assoc (t * x) t, hr]
  unfold t
  noncomm_ring

end EMG.Realize
