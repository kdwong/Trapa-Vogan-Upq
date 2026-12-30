import ClassicalFPP.BernsteinCompactRelativeHomology
import ClassicalFPP.LieInductionShapiro
import ClassicalFPP.RationalInductionTensorRelation

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction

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
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] [EnoughProjectives (Representations.{u} Q)]

local instance : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "BI" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DBI" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "Tᵛ" => finiteDualModule hB (restrictCompact r T)
local notation "F" => tensorRight (Tᵛ) hB
local notation "CQ" => coinvariantFunctor Q

set_option maxHeartbeats 700000 in
/-- Compact multiplicities of derived Bernstein induction are derived
simultaneous coinvariants after tensoring with the restricted contragredient. -/
def bernsteinCompactHomIsoDerivedCoinvariant (X : Representations.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ ((DBI) n).obj X) ≅ ((CQ).leftDerived n).obj ((F).obj X) := by
  let _ : (F).PreservesProjectiveObjects := tensorRight_preservesProjectiveObjects hB (Tᵛ)
  let J' := (F).mapProjectiveResolution J
  let e := bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
  let eJ := (Functor.mapHomologicalComplexCompIso e (.down ℕ)).app J.complex
  exact bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
      hC hfull i₀ h₀ T X J n ≪≫
    HomologicalComplex.homologyMapIso eJ n ≪≫ (J'.isoLeftDerivedObj (CQ) n).symm

variable (H : LieSubalgebra ℂ g) (R : GKCoordinates B H) [R.Presentation]
  (hi : (H.incl.toLinearMap.rTensor B).comp R.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp R.inclusion = Q.inclusion)
  (hder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  [EnoughProjectives (Representations.{u} R)]

local notation "LI" => lieInductionFunctor H Q R hQ hi hinc hder
local notation "ResH" => restrictLieFunctor H.incl hinc hi

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- For an enveloping-induced coefficient, derived Bernstein multiplicities
reduce to derived coinvariants over the inducing Lie algebra. -/
def bernsteinCompactHomIsoInducedDerivedCoinvariant (Z : Representations.{u} R) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ ((DBI) n).obj ((LI).obj Z)) ≅
      ((coinvariantFunctor R).leftDerived n).obj
        (tensorProduct Z ((ResH).obj (Tᵛ)) hB) := by
  let J := ProjectiveResolution.of ((LI).obj Z)
  let e := bernsteinCompactHomIsoDerivedCoinvariant D hD hDfin S hS hSfin r hP hQ
    hC hB hfull i₀ h₀ T ((LI).obj Z) J n
  let t := pairInducedTensorIso H Q R hQ hi hinc hder hB Z (Tᵛ)
  let s := (lieInductionDerivedCoinvariantIso H Q R hQ hi hinc hder n).app
    (tensorProduct Z ((ResH).obj (Tᵛ)) hB)
  exact e ≪≫ ((CQ).leftDerived n).mapIso t.symm ≪≫ s.symm

end ClassicalFPP.PairHecke
