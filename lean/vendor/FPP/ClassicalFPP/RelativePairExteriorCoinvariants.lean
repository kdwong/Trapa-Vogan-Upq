import ClassicalFPP.CompactCoinvariants
import ClassicalFPP.LieInductionCoinvariants
import ClassicalFPP.RationalInductionTensorRelation
import ClassicalFPP.RelativePairComplex

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

set_option allowUnsafeReducibility true in
attribute [local reducible] Representations.restrictLieFunctor Representations.inflate

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (Y : Representations.{u} P)

private abbrev restrictedCoefficient : Representations.{u} Q :=
  (restrictLieFunctor H.incl hinc hi).obj Y

local notation "Yᵣ" => restrictedCoefficient H P Q hi hinc Y
local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder
local notation "I" => relativeInducedPair H P Q hP hi hB hinc hder
local notation "A" => fun n ↦ tensorProduct (Z n) Yᵣ hB
local notation "T" => fun n ↦ tensorProduct (I n) Y hB
local notation "Ind" => RationalInduction.lieInductionFunctor H P Q hP hi hinc hder
local notation "CoinvInd" => RationalInduction.lieInductionCoinvariantIso H P Q hP hi hinc hder
local notation "τ" => fun n ↦ RationalInduction.pairInducedTensorIso H P Q hP hi hinc hder hB (Z n) Y

private def exteriorCoinvariantPairIso (n : ℕ) :
    letI := (A n).coaction
    ModuleCat.of ℂ (CompactHecke.RationalCoinvariants (C := B) (V := (A n).V)) ≅
      coinvariantSpace (A n) :=
  (Submodule.quotEquivOfEq _ _ (coinvariantRelations_eq_compact hQ (A n))).symm.toModuleIso

/-- Coinvariants of a relative projective term tensored with the coefficient are the
rational coinvariants of the exterior power with that coefficient. -/
def relativePairExteriorCoinvariantIso (n : ℕ) :
    letI := (A n).coaction
    ModuleCat.of ℂ (CompactHecke.RationalCoinvariants (C := B) (V := (A n).V)) ≅ coinvariantSpace (T n) :=
  exteriorCoinvariantPairIso H P Q hP hi hB hinc hder hQ Y n ≪≫
    ((CoinvInd).app (A n)).symm ≪≫ (coinvariantFunctor P).mapIso (τ n)

private theorem inducedCoinvariantInverse_generator (n : ℕ) (w : (A n).V) :
    (((CoinvInd).app (A n)).inv).hom ((coinvariantRelations (A n)).mkQ w) =
      (coinvariantRelations ((Ind).obj (A n))).mkQ
        (compactLieInducedGenerator H (A n).action w) := by
  let e := (CoinvInd).app (A n)
  let x := (coinvariantRelations ((Ind).obj (A n))).mkQ
    (compactLieInducedGenerator H (A n).action w)
  have h : e.hom.hom x = (coinvariantRelations (A n)).mkQ w :=
    RationalInduction.lieInductionCoinvariantIso_generator H P Q hP hi hinc hder (A n) w
  change e.inv.hom _ = x
  rw [← h]
  exact congrArg (fun f : coinvariantSpace ((Ind).obj (A n)) ⟶ _ ↦ f.hom x) e.hom_inv_id

/-- The term comparison sends an exterior tensor to the corresponding inducing tensor. -/
theorem relativePairExteriorCoinvariantIso_mkQ (n : ℕ) (z : (Z n).V) (v : Y.V) :
    letI := (A n).coaction
    ((relativePairExteriorCoinvariantIso H P Q hP hi hB hinc hder hQ Y n).hom).hom
      ((CompactHecke.coinvariantRelations B (A n).V).mkQ (z ⊗ₜ[ℂ] v)) =
    (coinvariantRelations (T n)).mkQ (compactLieInducedGenerator H (Z n).action z ⊗ₜ[ℂ] v) := by
  let e := (CoinvInd).app (A n)
  let t := (coinvariantFunctor P).map (τ n).hom
  change t.hom (e.inv.hom ((coinvariantRelations (A n)).mkQ (z ⊗ₜ[ℂ] v))) = _
  refine (congrArg t.hom (inducedCoinvariantInverse_generator H P Q hP hi hB hinc hder
    Y n (z ⊗ₜ[ℂ] v))).trans ?_
  let x := compactLieInducedGenerator H (A n).action (z ⊗ₜ[ℂ] v)
  have h : t.hom ((coinvariantRelations ((Ind).obj (A n))).mkQ x) =
      (coinvariantRelations (T n)).mkQ (linearMap (τ n).hom x) :=
    coinvariantFunctor_map_mkQ (τ n).hom x
  exact h.trans (congrArg (coinvariantRelations (T n)).mkQ
    (RationalInduction.pairInducedTensorHom_generator H P Q hP hi hinc hder hB (Z n) Y z v))

end ClassicalFPP.LieCochain
