import ClassicalFPP.BernsteinCommonHom
import ClassicalFPP.CompletedFiniteRestriction

noncomputable section

open CategoryTheory

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (Y : Representations.{u} P) [FiniteDimensional ℂ Y.V] (X : Representations.{u} Q)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "π" => action D hD hDfin hP
local notation "Y₀" => Representations.restrictCompact r Y
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "hY" => hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP Y

/-- Bernstein reciprocity into a finite-dimensional target uses ordinary restriction. -/
abbrev bernsteinFiniteHomEquiv : ((Ind).obj X ⟶ Y) ≃ₗ[ℂ] (X ⟶ Y₀) :=
  bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ Y hY X

local notation "β" => bernsteinFiniteHomEquiv D hD hDfin S hS hSfin r hP hQ Y

theorem bernsteinFiniteHomEquiv_apply (f : (Ind).obj X ⟶ Y) (x : X.V) (k : ℋ) :
    π Y k (Representations.linearMap (β X f) x) =
      Representations.linearMap f (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X k x) :=
  bernsteinHomEquivOfCommonUnit_apply D hD hDfin S hS hSfin r hP hQ Y hY X f x k

theorem bernsteinFiniteHomEquiv_precomp {X' : Representations.{u} Q} (a : X' ⟶ X)
    (f : (Ind).obj X ⟶ Y) :
    β X' ((Ind).map a ≫ f) = a ≫ β X f :=
  bernsteinHomEquivOfCommonUnit_precomp D hD hDfin S hS hSfin r hP hQ Y hY X a f

end ClassicalFPP.PairHecke
