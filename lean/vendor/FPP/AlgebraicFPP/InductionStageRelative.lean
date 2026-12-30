import AlgebraicFPP.InductionStageRestriction
import ClassicalFPP.RightInductionPBWAction

/-! Relative cohomology of compact multiplicities for a reductive induction stage. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalInduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
  [FiniteDimensional ℂ g] (Q : InductionStage P B)

local notation "hC" => R.separates
local notation "hB" => Q.ambientPresentation.separates
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "r" => Q.compact
local notation "M" => Q.restrictedCompactPair
local notation "s" => Q.compactLieRestriction
local notation "hK" => (P.tangentImagePresentation R.separates R.conjugate_inclusion).preservesBracket
local notation "hM" => Q.restrictedCompactPresentation.preservesBracket
local notation "hp" => P.tangentImagePair_adjoint hC R.conjugate_inclusion
local notation "hq" => P.tangentImagePair_restrict_adjoint hC R.conjugate_inclusion Q.compact
local notation "ip" => P.tangentImagePair_inclusion hC R.conjugate_inclusion
local notation "iq" => P.tangentImagePair_restrict_inclusion hC R.conjugate_inclusion Q.compact
local notation "dp" => R.adjoint_differential
local notation "dq" => Q.ambientPresentation.adjoint_differential
local notation "ResK" => P.compactRestrictionFunctor
local notation "ResM" => Q.restrictAmbientToCompact
local notation "H" => (M).tangentImage
local notation "L" => (M).tangentImagePair hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hi" => (M).tangentImagePair_adjoint hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hinc" => (M).tangentImagePair_inclusion hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hder" => Q.restrictedCompactPresentation.adjoint_differential
local notation "hL" => (M).inclusion.surjective_rangeRestrict
local notation "Co" => LieCochain.relativePairCoefficientCochainFunctor
  (H) (M) (L) (hM) (hi) hB (hinc) (hder) (hL)
local notation:max "CoH" n:arg => (Co) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n
local notation:max "Gᵀ" T:arg => tensorRight (finiteDualModule hB (restrictCompact s T)) hB

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

/-- Relative cochains for the compact multiplicity of a coefficient
with its full ambient Lie action. -/
abbrev compactCoefficientComplex (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (X : Representations.{0} Q.ambientPair) :=
  (Co).obj ((Gᵀ T).obj ((ResM).obj X))

/-- Relative cohomology computes multiplicity for the derived
change of compact group on the compact Lie algebra. -/
abbrev compactMultiplicityCohomologyIso
    (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (X : Representations.{0} Q.ambientPair) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ (zuckermanDerived hK hM (s).coordinate.toCoalgHom.toLinearMap n).obj
      ((ResM).obj X)) ≅ (Q.compactCoefficientComplex T X).homology n := by
  letI : EnoughInjectives (Representations.{0} M) := enoughInjectives hM
  let V := (ResM).obj X
  exact LieCochain.zuckermanCompactHomIsoRelativeCohomology
    H M L hM hi hB hinc hder hL Q.ambientPresentation.linearReductivity s hK
    P.inclusion.surjective_rangeRestrict R.linearReductivity T V
    (CategoryTheory.InjectiveResolution.of V) n

/-- Compact multiplicities on the induced representation, computed on
the same coefficient by restriction to the compact Lie algebra. -/
def compactHomIso (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (X : Representations.{0} Q.ambientPair) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ (ResK).obj ((Q.derived n).obj X)) ≅
      (Q.compactCoefficientComplex T X).homology n :=
  (((linearCoyoneda ℂ _).obj (Opposite.op T)).mapIso
    ((Q.derivedCompactIso n).app X)) ≪≫ Q.compactMultiplicityCohomologyIso T X n

end InductionStage

end ClassicalFPP
