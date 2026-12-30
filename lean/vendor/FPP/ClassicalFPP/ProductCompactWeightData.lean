import ClassicalFPP.ProductNoncompactRepresentation

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The complete compact weight data for the original real product,
with a positive weighted orthogonal Vogan norm. -/
def productCompactWeightData {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    CompactWeightData (productCartanPair P Q) where
  h := productCompactCartan P Q D₁.h D₂.h
  isCartan := inferInstance
  positiveElement := productCompactPositiveElement D₁ D₂
  regular := productCompactPositiveElement_regular D₁ D₂
  coroot := productCompactCoroot D₁ D₂
  coroot_normalized := productCompactCoroot_normalized D₁ D₂
  coroot_bracket := productCompactCoroot_bracket D₁ D₂
  weightForm := productCompactWeightForm D₁ D₂ a b
  symmetric := productCompactWeightForm_symmetric D₁ D₂ a b
  positive := productCompactWeightForm_positive D₁ D₂ ha hb
  reflection_invariant := productCompactWeightForm_reflection D₁ D₂ a b
  noncompact := productNoncompactSubcomodule D₁ D₂
  noncompact_carrier := productNoncompactSubcomodule_carrier D₁ D₂

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem productCompactWeightData_rho {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (productCompactWeightData D₁ D₂ ha hb).rho =
      productCompactWeightEquiv P Q D₁.h D₂.h (D₁.rho, D₂.rho) :=
  productCompactRho P Q D₁.h D₂.h D₁.positiveElement D₂.positiveElement

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The Vogan cost of the complete original product data is the weighted
sum of the factor Vogan costs. -/
theorem productCompactWeightData_cost {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (μ : Module.Dual ℂ D₁.h × Module.Dual ℂ D₂.h) :
    (productCompactWeightData D₁ D₂ ha hb).cost
      (productCompactWeightEquiv P Q D₁.h D₂.h μ) = a * D₁.cost μ.1 + b * D₂.cost μ.2 :=
  productCompactShiftedNorm D₁ D₂ a b μ

end ClassicalFPP
