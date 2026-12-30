import ClassicalFPP.SectionSixCompactUnitaryCoordinates
import ClassicalFPP.SectionFourDefiningComodule

/-! The rational defining representation of the actual compact unitary factor. -/

noncomputable section
open Matrix Module TauCeti.Comodule TauCeti.GeneralLinear ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem generalLinear_coefficient_comul {n : ℕ} {A : Type*} [CommRing A] [Bialgebra ℂ A]
    (f : coordinateHopfAlgebra ℂ n →ₐc[ℂ] A) (i j : Fin n) :
    Coalgebra.comul (R := ℂ) (f (genericMatrix ℂ n i j)) =
      ∑ k, f (genericMatrix ℂ n i k) ⊗ₜ[ℂ] f (genericMatrix ℂ n k j) := by
  rw [← CoalgHomClass.map_comp_comul_apply f]
  simp only [genericMatrix_apply, coordinateHopfAlgebra_comul_X, map_sum, TensorProduct.map_tmul]
  rfl

theorem generalLinear_coefficient_counit {n : ℕ} {A : Type*} [CommRing A] [Bialgebra ℂ A]
    (f : coordinateHopfAlgebra ℂ n →ₐc[ℂ] A) (i j : Fin n) :
    Coalgebra.counit (R := ℂ) (f (genericMatrix ℂ n i j)) = if i = j then 1 else 0 := by
  rw [CoalgHomClass.counit_comp_apply]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) (map_counit_genericMatrix ℂ n)

variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] L

def compactUnitaryFactorRestriction : coordinateHopfAlgebra ℂ (p + q) →ₐc[ℂ] B :=
  SectionFour.compactLeviGeneralLinearRestriction (p + q) (SectionFour.compactFactorSignedLevel p q 1)

theorem compactUnitaryFactorRestriction_matrix :
    (genericMatrix ℂ (p + q)).map (compactUnitaryFactorRestriction p q).toAlgHom =
      (compactUnitaryFactorUniversal p q).val :=
  SectionFour.compactLeviGeneralLinearRestriction_matrix _ _

theorem compactUnitaryFactorUniversal_comul (i j : Fin (p + q)) :
    Coalgebra.comul (R := ℂ) ((compactUnitaryFactorUniversal p q).val i j) =
      ∑ k, (compactUnitaryFactorUniversal p q).val i k ⊗ₜ[ℂ]
        (compactUnitaryFactorUniversal p q).val k j := by
  rw [← compactUnitaryFactorRestriction_matrix]
  exact generalLinear_coefficient_comul (compactUnitaryFactorRestriction p q) i j

theorem compactUnitaryFactorUniversal_counit (i j : Fin (p + q)) :
    Coalgebra.counit (R := ℂ) ((compactUnitaryFactorUniversal p q).val i j) =
      if i = j then 1 else 0 := by
  rw [← compactUnitaryFactorRestriction_matrix]
  exact generalLinear_coefficient_counit (compactUnitaryFactorRestriction p q) i j

def compactUnitaryDefiningRepresentation : RationalRepresentation L (Fin (p + q) → ℂ) :=
  SectionFour.definingMatrixComodule (compactUnitaryFactorUniversal p q).val
    (compactUnitaryFactorUniversal_comul p q) (compactUnitaryFactorUniversal_counit p q)

theorem compactUnitaryDefiningRepresentation_coefficients :
    SectionFour.rationalDefiningCoefficientMatrix (compactUnitaryDefiningRepresentation p q) =
      (compactUnitaryFactorUniversal p q).val :=
  SectionFour.definingMatrixComodule_coefficients _ _ _

theorem compactUnitaryDefiningRepresentation_point (f : B →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint f (compactUnitaryDefiningRepresentation p q)) =
      (compactUnitaryFactorUniversal p q).val.map f := by
  have h := SectionFour.rationalDefiningPointMatrix_eq (compactUnitaryDefiningRepresentation p q) (WithConv.toConv f)
  rw [compactUnitaryDefiningRepresentation_coefficients] at h
  exact h

end ClassicalFPP.SectionSix
