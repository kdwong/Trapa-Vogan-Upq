import Upq.Aq.Bottom
import Upq.Aq.GeneratorMap

/-! # Upper cochains in the compact quotient, for arbitrary coefficient modules -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q}

open Representations CategoryTheory LieCochain
attribute [local instance] Parabolic.compact_finite
namespace UpperFactor
variable {P : Parabolic G J} (A : UpperFactor P)
local notation "h" => P.compactLevi
local notation "Λ" => relativeExteriorGKModule (h) P.compactAtLevi P.compactLeviPair
  P.compactAtLeviPresentation.preservesBracket P.compactLevi_adj P.leviPresentation.separates
  P.compactLevi_incl P.compactAtLeviPresentation.adjoint_differential

def resolution : A.S.Source :=
  A.S.standard (h) P.compactLeviPair P.compactLevi_adj P.compactLevi_incl
    P.compactLevi_full A.below

abbrev Hom (V : Representations.{0} P.N.ambientPair) (j : ℕ) := A.term A.resolution V j

/-- The induction adjunction in degree $j$ of the relative resolution. -/
def onGenerators (V : Representations.{0} P.N.ambientPair) (j : ℕ) :
    A.Hom V j ≃ₗ[ℂ] ((Λ) j ⟶ (restrictLieFunctor (h).incl P.compactLevi_incl
      P.compactLevi_adj).obj (A.S.top (P.N.stage.restrictAmbientToCompact.obj V))) where
  toEquiv := RationalInduction.lieInducedHomEquiv (h) P.compactAtLevi P.compactLeviPair
    P.compactAtLeviPresentation.preservesBracket P.compactLevi_adj P.compactLevi_incl
    P.compactAtLeviPresentation.adjoint_differential ((Λ) j) (A.S.top (P.N.stage.restrictAmbientToCompact.obj V))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end UpperFactor
end Upq.Aq
