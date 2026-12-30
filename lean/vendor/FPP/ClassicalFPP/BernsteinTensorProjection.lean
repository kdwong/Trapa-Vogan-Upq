import ClassicalFPP.CompletedRestrictionTensor
import ClassicalFPP.LeftDerivedProjection
import ClassicalFPP.BernsteinDerived
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section
open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke
universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g]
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
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local instance bernsteinTensorRestrictedFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "F" => tensorRight T hC
local notation "F₀" => tensorRight (restrictCompact r T) hB
attribute [local irreducible] completedRestrictionFunctor bernsteinFunctor

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Bernstein induction commutes with tensoring by a finite-dimensional
ambient joint module, restricted on the inducing side. -/
def bernsteinTensorProjectionIso : (Ind) ⋙ (F) ≅ (F₀) ⋙ (Ind) := by
  let a := tensorDualAdjunction hC T
  let b := tensorDualAdjunction hB (restrictCompact r T)
  let adj := bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ
  let e := completedRestrictionTensorDualNatIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T
  exact (Adjunction.ofNatIsoRight (adj.comp a) e).leftAdjointUniq (b.comp adj)

variable [EnoughProjectives (Representations.{u} Q)]
local instance bernsteinTensor_preservesProjectives : (F₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (restrictCompact r T)
local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ

/-- The tensor projection in every derived degree, computed with any
projective resolution of the inducing module. -/
def bernsteinDerivedTensorIsoObj {X : Representations.{u} Q} (J : ProjectiveResolution X) (n : ℕ) :
    (F).obj ((LInd n).obj X) ≅ (LInd n).obj ((F₀).obj X) :=
  LeftDerived.projectionIsoObj (Ind) (F) (F₀)
    (bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T) n J

end ClassicalFPP.PairHecke
