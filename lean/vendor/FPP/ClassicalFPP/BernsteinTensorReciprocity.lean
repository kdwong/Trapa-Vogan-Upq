import ClassicalFPP.BernsteinTensorProjection

noncomputable section
open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule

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

local instance bernsteinReciprocityFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Res" => completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ
local notation "F₀" => tensorRight (restrictCompact r T) hB
local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (restrictCompact r T)) hB
local notation "a" => bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ
local notation "b" => tensorDualAdjunction hC T
local notation "c" => tensorDualAdjunction hB (restrictCompact r T)
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T
local notation "e" => completedRestrictionTensorDualNatIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T

attribute [local irreducible] completedRestrictionFunctor bernsteinFunctor

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Tensor projection and Bernstein reciprocity commute with tensor–Hom transposition. -/
theorem bernsteinTensorProjection_reciprocity
    (X : Representations.{u} Q) (Y : Representations.{u} P)
    (f : (Ind).obj ((F₀).obj X) ⟶ Y) :
    (a).homEquiv X ((G).obj Y)
        ((b).homEquiv ((Ind).obj X) Y ((p).hom.app X ≫ f)) ≫ (e).hom.app Y =
      (c).homEquiv X ((Res).obj Y)
        ((a).homEquiv ((F₀).obj X) Y f) := by
  let A := ((a).comp (b)).ofNatIsoRight (e)
  let B := (c).comp (a)
  have h : A.homEquiv X Y ((A.leftAdjointUniq B).hom.app X ≫ f) = B.homEquiv X Y f := by
    rw [Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  dsimp only [A, B] at h
  rw [Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at h
  exact h

end ClassicalFPP.PairHecke
