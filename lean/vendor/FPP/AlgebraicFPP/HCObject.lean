import SharedGK.Modules.Basic
import SharedGK.Subquotients.SubquotientCriterion

/-! The rational coaction of an arbitrary algebraic Harish-Chandra module,
including the modules on the factors of a Levi subgroup. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
universe u
variable {B l : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} (R : P.Presentation)
  (Z : HC.{u} R.pair)

/-- Forget the finiteness property, retaining the original ABPTV object. -/
abbrev inCoordinates : Representations.{u} (R := R) P := Z.obj

theorem inCoordinates_hc : (inCoordinates R Z).IsHarishChandra :=
  Z.obj.isHC_iff.mp Z.property

theorem inCoordinates_simple : Simple Z ↔ (inCoordinates R Z).IsIrreducible :=
  (HC.simple_iff Z).trans ((GK.simple_iff Z.obj).trans
    (Representations.simple_iff (inCoordinates R Z)).symm)

theorem inCoordinates_compact :
    R.action (inCoordinates R Z).coaction = Z.obj.compactAction :=
  Representations.action_coaction (inCoordinates R Z)

end ClassicalFPP.ABPTV
