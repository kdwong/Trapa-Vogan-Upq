import ClassicalFPP.SectionFourUnitarySplitReflection

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private theorem unitaryBlockDiagonal_mul {p q : ℕ}
    (A A' : Matrix (Fin p) (Fin p) ℂ) (B B' : Matrix (Fin q) (Fin q) ℂ) :
    unitaryBlockDiagonal A B * unitaryBlockDiagonal A' B' =
      unitaryBlockDiagonal (A * A') (B * B') := by
  unfold unitaryBlockDiagonal
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private theorem unitaryBlockDiagonal_commutes_signature {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ) :
    unitaryBlockDiagonal A B * unitarySignatureMatrix p q =
      unitarySignatureMatrix p q * unitaryBlockDiagonal A B := by
  unfold unitarySignatureMatrix
  rw [unitaryBlockDiagonal_mul, unitaryBlockDiagonal_mul]
  simp only [mul_one, one_mul, mul_neg, neg_mul]

private theorem unitaryMatrixConjugate_mul {n : ℕ} (s : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ((s : Matrix (Fin n) (Fin n) ℂ)⁻¹ * A * (s : Matrix (Fin n) (Fin n) ℂ)) *
        ((s : Matrix (Fin n) (Fin n) ℂ)⁻¹ * B * (s : Matrix (Fin n) (Fin n) ℂ)) =
      (s : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (A * B) * (s : Matrix (Fin n) (Fin n) ℂ) := by
  have hs := Matrix.mul_nonsing_inv (s : Matrix (Fin n) (Fin n) ℂ)
    ((Matrix.isUnit_iff_isUnit_det _).mp s.isUnit)
  calc
    _ = ((s : Matrix (Fin n) (Fin n) ℂ)⁻¹ * A) *
        ((s : Matrix (Fin n) (Fin n) ℂ) * (s : Matrix (Fin n) (Fin n) ℂ)⁻¹) * B *
          (s : Matrix (Fin n) (Fin n) ℂ) := by noncomm_ring
    _ = _ := by rw [hs, mul_one]; simp only [Matrix.mul_assoc]

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- The original compact Cartan commutes with its actual split Gram matrix. -/
theorem unitaryInducingCartan_commutes_gram (Q : C.BlockInductionCoordinates d B D)
    (k : D →ₐ[ℂ] ℂ) :
    Matrix.diagonal (unitaryInducingCartanCoordinate Q k) * d.splitGram Q.order =
      d.splitGram Q.order * Matrix.diagonal (unitaryInducingCartanCoordinate Q k) := by
  let f := k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom
  have hgram : (Q.splitBasis : UnitaryMatrixLie p q)⁻¹ * unitarySignatureMatrix p q *
      (Q.splitBasis : UnitaryMatrixLie p q) = d.splitGram Q.order := by
    rw [Matrix.inv_eq_left_inv Q.orthonormal]
    exact Q.hermitian
  have hc : C.compactCoordinateMatrix.map f * unitarySignatureMatrix p q =
      unitarySignatureMatrix p q * C.compactCoordinateMatrix.map f := by
    rw [unitaryCompactCoordinateMatrix_eval]
    exact unitaryBlockDiagonal_commutes_signature _ _
  rw [← unitaryInducingCartanMatrix_diagonal C Q k,
    unitarySplitCompactMatrix_eval, ← hgram,
    unitaryMatrixConjugate_mul, unitaryMatrixConjugate_mul, hc]

private theorem unitarySplitGram_reflected_entry (e : Fin (p + q) ≃ d.SplitSlot)
    (i : Fin (p + q)) (hne : unitarySplitReflection e i ≠ i) :
    d.splitGram e i (unitarySplitReflection e i) = 1 := by
  have hv : (e i).2.val ≠ (e i).2.rev.val := by
    intro h
    have he : (e i).2.rev = (e i).2 := Fin.ext h.symm
    apply hne
    simp only [unitarySplitReflection, he]
    change e.symm (e i) = i
    exact e.symm_apply_apply i
  have hi := (e i).2.isLt
  have hr : (e i).2.rev.val =
      (d.block (e i).1).topSize + (d.block (e i).1).bottomSize - ((e i).2.val + 1) := rfl
  have hs : (e i).2.val + (e i).2.rev.val + 1 =
      (d.block (e i).1).topSize + (d.block (e i).1).bottomSize := by omega
  have he : e (unitarySplitReflection e i) = ⟨(e i).1, (e i).2.rev⟩ := e.apply_symm_apply _
  have he₁ := congrArg (fun x : d.SplitSlot ↦ x.1) he
  have he₂ := congrArg (fun x : d.SplitSlot ↦ x.2.val) he
  have hp : (e i).1 = (e (unitarySplitReflection e i)).1 ∧
      (e i).2.val + (e (unitarySplitReflection e i)).2.val + 1 =
        (d.block (e i).1).topSize + (d.block (e i).1).bottomSize := by
    refine ⟨he₁.symm, ?_⟩
    rw [he₂]
    exact hs
  have hn : ¬ ((e i).2.val = (e (unitarySplitReflection e i)).2.val ∧
      (d.block (e i).1).topSize < (d.block (e i).1).bottomSize) := by
    intro h
    exact hv (h.1.trans he₂)
  unfold UnitaryBlockDatum.splitGram
  rw [if_pos hp, if_neg hn]

/-- The actual compact characters agree at the two coordinates of each
split pair, including the prescribed coordinates at a zero exponent. -/
theorem unitaryInducingCartanCoordinate_reflection (Q : C.BlockInductionCoordinates d B D)
    (k : D →ₐ[ℂ] ℂ) (i : Fin (p + q)) :
    unitaryInducingCartanCoordinate Q k (unitarySplitReflection Q.order i) =
      unitaryInducingCartanCoordinate Q k i := by
  by_cases h : unitarySplitReflection Q.order i = i
  · rw [h]
  have hc := congrArg (fun M : UnitaryMatrixLie p q ↦ M i (unitarySplitReflection Q.order i))
    (unitaryInducingCartan_commutes_gram Q k)
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
  rw [unitarySplitGram_reflected_entry Q.order i h, mul_one, one_mul] at hc
  exact hc.symm

/-- The full original angular translation character is exactly the
determinant power; this includes the paired and unmatched coordinates. -/
theorem unitaryCompactTranslationCharacter_eq_det (Q : C.BlockInductionCoordinates d B D)
    (hd : d.IsValid) (a : ℤ) (k : D →ₐ[ℂ] ℂ) :
    unitaryCompactTranslationCharacter Q a k =
      ((C.splitCompactMatrix Q.splitBasis).map
        (k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom)).det ^ a :=
  unitaryCompactTranslationCharacter_eq_det_of_reflection Q hd a k
    (unitaryInducingCartanCoordinate_reflection Q k)

end ClassicalFPP.SectionFour
