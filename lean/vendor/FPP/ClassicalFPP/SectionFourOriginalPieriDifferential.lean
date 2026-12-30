import ClassicalFPP.SectionFourOriginalCompactTypes

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local instance : Module.Free ℂ A := Module.Free.of_divisionRing ℂ A
local instance : Module.Flat ℂ A := Module.Flat.of_free
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "D" => originalNativeCompactWeightData n
local notation "C" => originalNativeSymplecticMatrixCoordinates n
local notation "F" => originalNativeCompactLieEquiv n
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem matrixAction_of_original_embedding
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (d : RationalRepresentation A₀ W)
    (j : letI := d; letI := (P).adjoint; Hom ℂ A W g)
    (e : W →ₗ[ℂ] LieAlgebra.Symplectic.sp (Fin n) ℂ) (he : Function.Injective e)
    (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hcoord : ∀ w, (C).lie (j w) = e w)
    (haction : ∀ Y w, ⁅symplecticLevi Y, e w⁆ = e (σ Y w)) :
    originalCompactMatrixAction n d = σ := by
  letI := d
  letI := (P).adjoint
  apply LieHom.ext
  intro Y
  apply LinearMap.ext
  intro w
  apply he
  let t := originalCompactTangentEquiv n ((F).symm Y)
  have hd := differential_natural t j w
  rw [(P).adjoint_differential, originalCompactTangentEquiv_inclusion] at hd
  have hm := congrArg (C).lie hd
  rw [(C).lie.map_lie, originalNativeCompactLieEquiv_coordinates,
    (F).apply_symm_apply, hcoord, hcoord, haction] at hm
  exact hm.symm

/-- The actual rational upper symmetric-square action has the original
matrix differential used in the tensor-product occurrence calculation. -/
theorem originalUpperCoaction_matrixAction
    (d : RationalRepresentation A₀ (symmetricMatrices (Fin n)))
    (i : letI := (P).adjoint; letI := d; letI := (D).noncompact.instComodule;
      Hom ℂ A (symmetricMatrices (Fin n)) (D).noncompact)
    (hi : i.toLinearMap = symplecticNativeUpper (C) (D)) :
    originalCompactMatrixAction n d = symmetricMatrixLieHom := by
  letI := (P).adjoint
  letI := d
  letI := (D).noncompact.instComodule
  let j := (D).noncompact.subtype.comp i
  apply matrixAction_of_original_embedding n d j symplecticUpper symplecticUpper_injective
    symmetricMatrixLieHom
  · intro B
    change (C).lie ((i.toLinearMap B).val) = symplecticUpper B
    rw [hi]
    change (C).lie ((C).lie.symm (symplecticUpper B)) = _
    exact (C).lie.apply_symm_apply _
  · exact symplecticUpper_lie

/-- The actual rational lower symmetric-square action has the original
contragredient differential. -/
theorem originalLowerCoaction_matrixAction
    (d : RationalRepresentation A₀ (symmetricMatrices (Fin n)))
    (i : letI := (P).adjoint; letI := d; letI := (D).noncompact.instComodule;
      Hom ℂ A (symmetricMatrices (Fin n)) (D).noncompact)
    (hi : i.toLinearMap = symplecticNativeLower (C) (D)) :
    originalCompactMatrixAction n d = dualSymmetricMatrixLieHom := by
  letI := (P).adjoint
  letI := d
  letI := (D).noncompact.instComodule
  let j := (D).noncompact.subtype.comp i
  apply matrixAction_of_original_embedding n d j symplecticLower symplecticLower_injective
    dualSymmetricMatrixLieHom
  · intro B
    change (C).lie ((i.toLinearMap B).val) = symplecticLower B
    rw [hi]
    change (C).lie ((C).lie.symm (symplecticLower B)) = _
    exact (C).lie.apply_symm_apply _
  · intro Y B
    simpa only [dualSymmetricMatrixLieHom_apply] using symplecticLower_lie Y B

end ClassicalFPP.SectionFour
