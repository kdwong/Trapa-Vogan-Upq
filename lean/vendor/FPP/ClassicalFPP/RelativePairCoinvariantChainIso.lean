import ClassicalFPP.CompactPairExterior
import ClassicalFPP.PairTensorCoinvariantAdjunction
import ClassicalFPP.RelativePairExteriorCoinvariants
import ClassicalFPP.RelativePairCoinvariantBoundary

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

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

set_option allowUnsafeReducibility true in
attribute [local reducible] Representations.restrictLieFunctor Representations.inflate

local notation "C" => compactPairRelativeChainComplex H P Q hP hi hB Y
local notation "R" => relativePairTensorCoinvariantComplex H P Q hP hi hB hinc hder Y
local notation "E" => compactPairExteriorEquiv H P Q hP hi hB hinc hder Y hQ
local notation "F" => relativePairExteriorCoinvariantIso H P Q hP hi hB hinc hder hQ Y
local notation "S" => relativePairTensorCoinvariantMap H P Q hP hi hB hinc hder Y
local notation "π" => compactPairRelativeChainProjection H P Q hP hi hB Y

section

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
  {a b : TauCeti.Comodule ℂ B V}

private abbrev compactQuotient (c : TauCeti.Comodule ℂ B V) :=
  letI := c
  ModuleCat.of ℂ (V ⧸ CompactHecke.coinvariantRelations B V)

private def equalCoinvariants (h : a = b) : compactQuotient a ≅ compactQuotient b := by
  cases h
  exact Iso.refl _

private theorem equalCoinvariants_mkQ (h : a = b) (v : V) :
    (equalCoinvariants h).hom.hom (letI := a; (CompactHecke.coinvariantRelations B V).mkQ v) =
      (letI := b; (CompactHecke.coinvariantRelations B V).mkQ v) := by
  cases h
  rfl

end

local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder
local notation "Yᵣ" => Functor.obj (restrictLieFunctor H.incl hinc hi) Y
local notation "δ" => rationalChainComodule (quotientAdjointComodule H P Q hi hB) Y.coaction

private theorem exterior_coaction_eq (n : ℕ) :
    δ n = (tensorProduct (Z n) Yᵣ hB).coaction := by
  symm
  refine (tensorProduct_coaction (Z n) Yᵣ hB).trans ?_
  have h : (Yᵣ).coaction = Y.coaction := inflate_coaction H.incl hinc hi Y
  rw [relativeExterior_coaction, h]
  rfl

local notation "E₀" => exterior_coaction_eq H P Q hP hi hB hinc hder Y

private def termIso (n : ℕ) : (C).X n ≅ (R).X n :=
  (E n).toModuleIso ≪≫ equalCoinvariants (E₀ n) ≪≫ F n

local notation "e" => termIso H P Q hP hi hB hinc hder hQ Y

private theorem termIso_projection (n : ℕ) (w : Chains g Y.V n) :
    (e n).hom.hom (π n w) = S n w := by
  have h : (e n).hom.hom.comp (π n) = S n := by
    apply TensorProduct.ext'
    intro z v
    change (F n).hom.hom ((equalCoinvariants (E₀ n)).hom.hom
      (E n (π n (z ⊗ₜ[ℂ] v)))) = S n (z ⊗ₜ[ℂ] v)
    have e₀ := compactPairExteriorEquiv_projection H P Q hP hi hB hinc hder Y hQ n (z ⊗ₜ[ℂ] v)
    have e₁ : quotientChainMap H.toSubmodule n (z ⊗ₜ[ℂ] v) =
        exteriorPower.map n H.toSubmodule.mkQ z ⊗ₜ[ℂ] v := rfl
    rw [e₀, e₁]
    refine (congrArg (F n).hom.hom (equalCoinvariants_mkQ (E₀ n)
      (exteriorPower.map n H.toSubmodule.mkQ z ⊗ₜ[ℂ] v))).trans ?_
    exact (relativePairExteriorCoinvariantIso_mkQ H P Q hP hi hB hinc hder hQ Y n
      (exteriorPower.map n H.toSubmodule.mkQ z) v).trans
      (relativePairTensorCoinvariantMap_tmul H P Q hP hi hB hinc hder Y n z v).symm
  exact DFunLike.congr_fun h w

/-- The compact relative Lie algebra complex is the simultaneous coinvariant
complex of the standard relative projective resolution with that coefficient. -/
def relativePairTensorCoinvariantChainIso : C ≅ R := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ e n) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := compactPairRelativeChainProjection_surjective H P Q hP hi hB Y (j + 1) z
  symm
  change (e j).hom.hom (((C).d (j + 1) j).hom (π (j + 1) w)) =
    ((R).d (j + 1) j).hom ((e (j + 1)).hom.hom (π (j + 1) w))
  rw [compactPairRelativeChainProjection_boundary, termIso_projection, termIso_projection,
    relativePairTensorCoinvariantMap_boundary]


/-- On absolute representatives, the actual chain isomorphism uses the relative generator. -/
theorem relativePairTensorCoinvariantChainIso_projection (n : ℕ) (w : Chains g Y.V n) :
    (relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y).hom.f n
        (compactPairRelativeChainProjection H P Q hP hi hB Y n w) =
      relativePairTensorCoinvariantMap H P Q hP hi hB hinc hder Y n w :=
  termIso_projection H P Q hP hi hB hinc hder hQ Y n w

set_option backward.isDefEq.respectTransparency false in
/-- The inverse chain comparison sends the standard exterior generator to its actual relative class. -/
theorem relativePairTensorCoinvariantChainIso_inv_tmul (n : ℕ) (w : ⋀[ℂ]^n g) (y : Y.V) :
    (relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y).inv.f n
        ((coinvariantRelations (tensorProduct ((relativePairComplex H P Q hP hi hB hinc hder).X n) Y hB)).mkQ
          (compactLieInducedGenerator H (relativeExteriorGKModule H P Q hP hi hB hinc hder n).action
            (exteriorPower.map n H.toSubmodule.mkQ w) ⊗ₜ[ℂ] y)) =
      compactPairRelativeChainProjection H P Q hP hi hB Y n (w ⊗ₜ[ℂ] y) := by
  let e₀ := relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y
  have he := relativePairTensorCoinvariantChainIso_projection H P Q hP hi hB hinc hder hQ Y n (w ⊗ₜ[ℂ] y)
  rw [relativePairTensorCoinvariantMap_tmul] at he
  exact (congrArg (fun x ↦ e₀.inv.f n x) he).symm.trans
    (congrArg (fun f ↦ f (compactPairRelativeChainProjection H P Q hP hi hB Y n (w ⊗ₜ[ℂ] y)))
      (HomologicalComplex.congr_hom e₀.hom_inv_id n))

variable {Y' : Representations.{u} P} (f : Y ⟶ Y')

local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "R'" => relativePairTensorCoinvariantComplex H P Q hP hi hB hinc hder Y'
local notation "S'" => relativePairTensorCoinvariantMap H P Q hP hi hB hinc hder Y'
local notation "e'" => termIso H P Q hP hi hB hinc hder hQ Y'

/-- A morphism of coefficients induces a map on the coinvariants of the tensored relative resolution. -/
def relativePairTensorCoinvariantChainMap : R ⟶ R' :=
  (NatTrans.mapHomologicalComplex
    (Functor.whiskerRight (tensorRightFactorNatTrans hB f) (coinvariantFunctor P))
    (ComplexShape.down ℕ)).app (K)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative chain comparison commutes with morphisms of coefficients. -/
theorem relativePairTensorCoinvariantChainIso_naturality :
    compactPairRelativeCoefficientChainMap H P Q hP hi hB f ≫
        (relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y').hom =
      (relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y).hom ≫
        relativePairTensorCoinvariantChainMap H P Q hP hi hB hinc hder Y f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := compactPairRelativeChainProjection_surjective H P Q hP hi hB Y n x
  let F₀ := exteriorChainMap (LinearMap.id : g →ₗ[ℂ] g) (linearMap f) n
  let r := (relativePairTensorCoinvariantChainMap H P Q hP hi hB hinc hder Y f).f n
  let c := (compactPairRelativeCoefficientChainMap H P Q hP hi hB f).f n
  change (e' n).hom.hom (c.hom (π n w)) = r.hom ((e n).hom.hom (π n w))
  rw [compactPairRelativeCoefficientChainMap_projection, termIso_projection, termIso_projection]
  have hn : (S' n).comp F₀ = r.hom.comp (S n) := by
    apply TensorProduct.ext'
    intro z v
    have he : F₀ (z ⊗ₜ[ℂ] v) = z ⊗ₜ[ℂ] linearMap f v := by
      unfold F₀ exteriorChainMap
      rw [exteriorPower.map_id, TensorProduct.map_tmul, LinearMap.id_apply]
    simp only [LinearMap.comp_apply, he]
    let I := (K).X n
    let Zₙ := relativeExteriorGKModule H P Q hP hi hB hinc hder n
    let u : I.V := compactLieInducedGenerator H Zₙ.action (exteriorPower.map n H.toSubmodule.mkQ z)
    let a := tensorRightFactorMap hB I f
    change (coinvariantRelations (tensorProduct I Y' hB)).mkQ (u ⊗ₜ[ℂ] linearMap f v) =
      ((coinvariantFunctor P).map a).hom ((coinvariantRelations (tensorProduct I Y hB)).mkQ (u ⊗ₜ[ℂ] v))
    rw [coinvariantFunctor_map_mkQ]
    rfl
  exact LinearMap.congr_fun hn w

end ClassicalFPP.LieCochain
