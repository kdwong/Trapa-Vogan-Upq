import AlgebraicFPP.InductionStageCompact

/-! The compact tangent quotient and its differential. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]

namespace InductionStage
variable [FiniteDimensional ℂ g] (I : InductionStage P B)

/-- The smaller compact tangent regarded in the ambient compact
Lie algebra. -/
abbrev compactTangent : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ P.tangentImage :=
  (SectionFour.coordinateRestrictedPair (P.tangentImagePair R.separates
    R.conjugate_inclusion) I.compact.coordinate).inclusion

theorem compactTangent_val (t : AlgebraicGroupLieAlgebra ℂ B) :
    (I.compactTangent t).val = I.ambientPair.inclusion t :=
  DFunLike.congr_fun (P.tangentImagePair_restrict_inclusion R.separates
    R.conjugate_inclusion I.compact) t

theorem mem_compactLeviImage (x : P.tangentImage) :
    x ∈ I.compactLeviImage.toSubmodule ↔
      x.val ∈ LinearMap.range I.ambientPair.inclusion.toLinearMap := by
  change (∃ t, I.compactTangent t = x) ↔ _
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,(I.compactTangent_val t).symm⟩
  rintro ⟨t,ht⟩
  exact ⟨t,Subtype.ext ((I.compactTangent_val t).trans ht)⟩

theorem compactGrade_mk (t : AlgebraicGroupLieAlgebra ℂ B) (x : P.tangentImage) :
    I.compactGrade t (I.compactLeviImage.toSubmodule.mkQ x) =
      I.compactLeviImage.toSubmodule.mkQ ⁅I.compactTangent t,x⁆ := rfl

end InductionStage

end ClassicalFPP
