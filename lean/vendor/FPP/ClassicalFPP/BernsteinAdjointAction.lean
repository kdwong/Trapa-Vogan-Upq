import ClassicalFPP.BernsteinAdjunction
import ClassicalFPP.BernsteinDerived
import ClassicalFPP.LeftDerivedProjection
import ClassicalFPP.ZuckermanAdjointAction

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C d) x = ⁅P.inclusion d, x⁆)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)

local notation "U" => adjointModule P hP hder
local notation "U₀" => restrictCompact r (U)
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Res" => completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Adj" => bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ
local notation "F" => tensorRight (U) hC
local notation "F₀" => tensorRight (U₀) hB
local notation "μ" => adjointActionNatTrans P hP hder hC
local notation "ν" => restrictedAdjointAction r hP hder hB

local instance adjointFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ g)

local instance restrictedAdjointFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ g)

local notation "G" => tensorRight (finiteDualModule hC (U)) hC
local notation "G₀" => tensorRight (finiteDualModule hB (U₀)) hB
local notation "μᵛ" => transposeTensorEvaluation hC (U) (μ)
local notation "νᵛ" => transposeTensorEvaluation hB (U₀) (ν)
local notation "a" => tensorDualAdjunction hC (U)
local notation "b₀" => tensorDualAdjunction hB (U₀)

attribute [local irreducible] completedRestrictionFunctor bernsteinFunctor

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Bernstein projection isomorphism obtained from the tensor identity
for completed restriction. -/
def bernsteinAdjointTensorIso (e : G ⋙ Res ≅ Res ⋙ G₀) : Ind ⋙ F ≅ F₀ ⋙ Ind := by
  let a₁ : F ⊣ G := a
  let a₂ : F₀ ⊣ G₀ := b₀
  let adj : Ind ⊣ Res := Adj
  exact (Adjunction.ofNatIsoRight (adj.comp a₁) e).leftAdjointUniq (a₂.comp adj)

variable [EnoughProjectives (Representations.{u} Q)]

local instance restrictedAdjoint_preservesProjectives : (F₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (U₀)

local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- If completed restriction identifies the transposes of the two adjoint
evaluations, then the Bernstein projection identifies the Lie algebra action
on each derived object with the derived image of the inducing action. -/
theorem bernsteinDerived_adjointAction_of_completion
    (e : G ⋙ Res ≅ Res ⋙ G₀)
    (he : ∀ Y : Representations.{u} P,
      let u : Y ⟶ (G).obj Y := (μᵛ).app Y
      let v : (Res).obj Y ⟶ (G₀).obj ((Res).obj Y) := (νᵛ).app ((Res).obj Y)
      let i : (Res).obj ((G).obj Y) ⟶ (G₀).obj ((Res).obj Y) := e.hom.app Y
      (Res).map u ≫ i = v)
    {X : Representations.{u} Q} (J : ProjectiveResolution X) (n : ℕ) :
    (LeftDerived.projectionIsoObj (Ind) (F) (F₀)
      (bernsteinAdjointTensorIso D hD hDfin S hS hSfin r hP hQ hder hC hB e) n J).hom ≫
      (LInd n).map ((ν).app X) = (μ).app ((LInd n).obj X) := by
  let η := bernsteinAdjointTensorIso D hD hDfin S hS hSfin r hP hQ hder hC hB e
  exact LeftDerived.projectionIsoObj_app_compatibility (Ind) (F) (F₀) η n (μ) (ν)
    (leftAdjointProjection_evaluation (Adj) (a) (b₀) e (μ) (ν) he) J

end ClassicalFPP.PairHecke
