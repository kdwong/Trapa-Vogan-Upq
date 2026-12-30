import ClassicalFPP.BernsteinTensorCurried
import ClassicalFPP.CompletedRestrictionAdjoint

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C d) x = ⁅P.inclusion d, x⁆)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)

local notation "U" => adjointModule P hP hder
local notation "U₀" => restrictCompact r (U)
local notation "μ" => adjointActionNatTrans P hP hder hC
local notation "ν" => restrictedAdjointAction r hP hder hB
local notation "μᵛ" => adjointActionCurried P hP hder hC
local notation "νᵛ" => transposeTensorEvaluation hB (U₀) (ν)
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (U)
local notation "Res" => completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ

local instance bcaAmbientFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ g)
local instance bcaRestrictedFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ g)

attribute [local irreducible] bernsteinFunctor completedRestrictionFunctor

set_option maxHeartbeats 1850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem bernsteinCurriedAdjoint_projection_evaluation (Y : Representations.{u} Q) :
    (p).hom.app Y ≫ (Ind).map ((ν).app Y) = (μ).app ((Ind).obj Y) := by
  let A : (Ind) ⊣ (Res) := bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ
  let e := completedRestrictionTensorDualNatIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (U)
  have he (Z : Representations.{u} P) :
      (Res).map ((μᵛ).app Z) ≫ e.hom.app Z = (νᵛ).app ((Res).obj Z) :=
    completedRestriction_adjointAction D hD hDfin S hS hSfin r hP hQ i₀ h₀ hder hC hB Z
  exact leftAdjointProjection_evaluation A (tensorDualAdjunction hC (U))
    (tensorDualAdjunction hB (U₀)) e (μ) (ν) he Y

variable [EnoughProjectives (Representations.{u} Q)]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transpose of the Lie algebra action on a derived Bernstein module
corresponds to the derived transpose of the inducing action. -/
theorem bernsteinDerived_adjointAction_curried {X : Representations.{u} Q}
    (J : ProjectiveResolution X) (n : ℕ) :
    (μᵛ).app (((LInd) n).obj X) ≫
      (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hC hB (U) J n).hom =
    ((LInd) n).map ((νᵛ).app X) :=
  bernsteinDerivedTensorProjection_transpose D hD hDfin S hS hSfin r hP hQ
    i₀ h₀ hC hB (U) (μ) (ν)
    (bernsteinCurriedAdjoint_projection_evaluation D hD hDfin S hS hSfin r hP hQ i₀ h₀ hder hC hB) J n

end ClassicalFPP.PairHecke
