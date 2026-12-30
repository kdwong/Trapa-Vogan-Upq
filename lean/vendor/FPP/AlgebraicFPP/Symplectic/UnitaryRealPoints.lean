import ClassicalFPP.SectionFourUnitaryCartanCoordinates

/-! Effect of the compact real structure on the matrix coordinates
of the defining representation, in the compact and the split bases. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

private theorem blockStar (U : Matrix (Fin p) (Fin p) ℂ) (V : Matrix (Fin q) (Fin q) ℂ) :
    (unitaryBlockDiagonal U V).conjTranspose =
      unitaryBlockDiagonal U.conjTranspose V.conjTranspose := by
  apply Matrix.ext
  intro i j
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [Matrix.conjTranspose_apply,unitaryBlockDiagonal,hi,hj]

theorem coordinate_star (C : UnitaryMatrixCoordinates F) (k : Kpts) :
    C.compactCoordinateMatrix.map (F.conjugation.coordinate.point k).ofConv =
      (C.compactCoordinateMatrix.map (k⁻¹).ofConv).conjTranspose := by
  rw [unitaryCompactCoordinateMatrix_eval,unitaryCompactCoordinateMatrix_eval,blockStar]
  have h := C.compactConjugation k
  simp only [WithConv.toConv_ofConv,C.compact.points.map_inv k,Prod.fst_inv,Prod.snd_inv,
    ← Matrix.GeneralLinearGroup.coe_inv] at h ⊢
  exact congrArg₂ unitaryBlockDiagonal h.1 h.2

theorem split_coordinate_star (k : Kpts) :
    (C.splitCompactMatrix Q.splitBasis).map (F.conjugation.coordinate.point k).ofConv =
      ((C.splitCompactMatrix Q.splitBasis).map (k⁻¹).ofConv).conjTranspose := by
  rw [unitarySplitCompactMatrix_eval,unitarySplitCompactMatrix_eval,
    Matrix.inv_eq_left_inv Q.orthonormal,C.coordinate_star,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem coordinate_star_apply (C : UnitaryMatrixCoordinates F) (k : Kpts)
    (i j : Fin (p+q)) :
    (F.conjugation.coordinate.point k).ofConv (C.compactCoordinateMatrix i j) =
      conj ((k⁻¹).ofConv (C.compactCoordinateMatrix j i)) :=
  congrArg (fun T : M ↦ T i j) (C.coordinate_star k)

theorem split_coordinate_star_apply (k : Kpts) (i j : Fin (p+q)) :
    (F.conjugation.coordinate.point k).ofConv (C.splitCompactMatrix Q.splitBasis i j) =
      conj ((k⁻¹).ofConv (C.splitCompactMatrix Q.splitBasis j i)) :=
  congrArg (fun T : M ↦ T i j) (split_coordinate_star Q k)

end UnitaryMatrixCoordinates
end ClassicalFPP
