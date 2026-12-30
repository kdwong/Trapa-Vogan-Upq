import AlgebraicFPP.DerivedCompactEmbedding
import AlgebraicFPP.ParabolicInductionStage
import AlgebraicFPP.Symplectic.PresentedInnerAction
import SharedGK.RationalRepresentations.Reductivity

/-! Exterior compact directions for a parabolic in a presented reductive pair. -/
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

omit R in
/-- Equivariance of the tangent inclusion follows from the given
presentation, also for a reductive Lie algebra with centre. -/
theorem GKCoordinates.Presentation.conjugate_inclusion (S : P.Presentation)
    (p : WithConv (A →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ A) :
    atPoint p.ofConv P.adjoint (P.inclusion D) = P.inclusion (conjugateTangent p D) := by
  rw [S.atPoint_inner_tangent,SectionFour.innerCoordinateEquiv_tangent]

namespace InductionStage
variable [FiniteDimensional ℂ g] (I : InductionStage P B)

abbrev compactLeviImage : LieSubalgebra ℂ P.tangentImage :=
  P.restrictedTangentImage R.separates R.conjugate_inclusion I.compact

/-- The quotient of the ambient compact Lie algebra by that of
the inducing subgroup. -/
abbrev compactDirections := P.tangentImage ⧸ I.compactLeviImage.toSubmodule

abbrev compactGrade (t : AlgebraicGroupLieAlgebra ℂ B) :
    Module.End ℂ I.compactDirections :=
  P.compactTangentQuotientGrading R.separates R.conjugate_inclusion I.compact t

abbrev exteriorCompact (n : ℕ) : TauCeti.Comodule ℂ B (⋀[ℂ]^n I.compactDirections) :=
  P.compactTangentExteriorCoaction R.separates R.conjugate_inclusion I.compact
    I.ambientPresentation.separates I.ambientPresentation.conjugate_inclusion n

theorem exteriorCompact_action (n : ℕ) (t : AlgebraicGroupLieAlgebra ℂ B) :
    letI := I.exteriorCompact n
    RationalComodule.lieAction (B := B) (⋀[ℂ]^n I.compactDirections) t =
      LieCochain.exteriorAction (I.compactGrade t) n :=
  P.compactTangentExteriorCoaction_lieAction R.separates R.conjugate_inclusion I.compact
    I.ambientPresentation.separates I.ambientPresentation.preservesBracket
    I.ambientPresentation.adjoint_differential I.ambientPresentation.conjugate_inclusion n t

theorem compact_embedding (U : Representations.{0} I.parabolicPair)
    (n : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    let E := ⋀[ℂ]^n I.compactDirections
    letI := c
    letI := (I.induced n U).coaction
    letI := I.exteriorCompact n
    letI := corestrictRationalComodule I.compact.coordinate.toCoalgHom c
    letI := tensor ℂ B E V
    letI := (I.coinduction.obj U).coaction
    ∃ f : Hom ℂ A V (I.induced n U).V →ₗ[ℂ] Hom ℂ B (E ⊗[ℂ] V) (I.coinduction.obj U).V,
      Function.Injective f :=
  P.zuckerman_compact_embedding R.separates R.conjugate_inclusion I.compact
    I.ambientPresentation.separates R.preservesBracket I.ambientPresentation.preservesBracket
    R.injective R.adjoint_differential I.ambientPresentation.adjoint_differential
    I.ambientPresentation.conjugate_inclusion R.linearReductivity
    I.ambientPresentation.linearReductivity (I.coinduction.obj U) n V c

end InductionStage

end ClassicalFPP
