import ClassicalFPP.EnvelopingChainEvaluation
import ClassicalFPP.PairCoinvariantAdjunction
import ClassicalFPP.RelativePairComplex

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
  (Y : Representations.{u} P)

local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder
local notation "I" => relativeInducedPair H P Q hP hi hB hinc hder
local notation "T" => fun n ↦ tensorProduct (I n) Y hB

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "b" => LieHom.toLinearMap (LieAlgebra.ad ℂ g)
local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "D" => relativePairBoundary H P Q hP hi hB hinc hder
local notation "q" => fun n ↦ Submodule.mkQ (coinvariantRelations (T n))

local instance envelopingChainAddCommGroup (n : ℕ) : AddCommGroup (Chains g U n) :=
  TensorProduct.addCommGroup

private abbrev envelopingTermProjection (n : ℕ) :
    Chains g U n →ₗ[ℂ] RelativeChains envelopingChainAction b H.toSubmodule n :=
  (relativeChainRelations envelopingChainAction b H.toSubmodule n).mkQ

private abbrev envelopingTermLift (n : ℕ) : Chains g U n →ₗ[ℂ] (I n).V :=
  (relativeEnvelopingInducedEquiv H n).toLinearMap.comp (envelopingTermProjection H n)

local notation "L" => envelopingTermLift H P Q hP hi hB hinc hder

private theorem envelopingTermLift_one (n : ℕ) (w : ⋀[ℂ]^n g) :
    L n (w ⊗ₜ[ℂ] (1 : U)) =
      compactLieInducedGenerator H (Z n).action (exteriorPower.map n H.toSubmodule.mkQ w) :=
  relativeEnvelopingInducedEquiv_mkQ H n w 1

private theorem envelopingTermLift_ι (n : ℕ) (w : ⋀[ℂ]^n g) (x : g) :
    L n (w ⊗ₜ[ℂ] ι x) = (I n).action x (L n (w ⊗ₜ[ℂ] (1 : U))) := by
  let Zₙ := Z n
  let p := (compactLieInductionRelations H Zₙ.action).mkQ
  let t := exteriorPower.map n H.toSubmodule.mkQ w
  have h (u : U) : L n (w ⊗ₜ[ℂ] u) = p (u ⊗ₜ[ℂ] t) :=
    relativeEnvelopingInducedEquiv_mkQ H n w u
  rw [h, h]
  change p (ι x ⊗ₜ[ℂ] t) = ι x • p ((1 : U) ⊗ₜ[ℂ] t)
  rw [← p.map_smul]
  apply congrArg p
  change ι x ⊗ₜ[ℂ] t = (ι x * 1) ⊗ₜ[ℂ] t
  rw [mul_one]

private theorem envelopingTermLift_boundary (n : ℕ) (w : Chains g U (n + 1)) :
    linearMap (D n) (L (n + 1) w) = L n (boundary envelopingChainAction b n w) := by
  let p := envelopingTermProjection H (n + 1)
  change relativeInductionBoundary H n (relativeEnvelopingInducedEquiv H (n + 1) (p w)) = _
  rw [relativeInductionBoundary_inducedEquiv] <;> rfl

/-- The map from absolute chains into the coinvariant space of the tensored standard term. -/
def relativePairTensorCoinvariantMap (n : ℕ) : Chains g Y.V n →ₗ[ℂ] coinvariantSpace (T n) :=
  (q n).comp (((L n).comp ((TensorProduct.mk ℂ (⋀[ℂ]^n g) U).flip 1)).rTensor Y.V)

local notation "F" => relativePairTensorCoinvariantMap H P Q hP hi hB hinc hder Y

/-- On absolute exterior tensors, the map uses the inducing generator and then the quotient to coinvariants. -/
theorem relativePairTensorCoinvariantMap_tmul (n : ℕ) (w : ⋀[ℂ]^n g) (v : Y.V) :
    F n (w ⊗ₜ[ℂ] v) =
      q n (compactLieInducedGenerator H (Z n).action (exteriorPower.map n H.toSubmodule.mkQ w) ⊗ₜ[ℂ] v) :=
  congrArg (fun z : (I n).V ↦ q n (z ⊗ₜ[ℂ] v))
    (envelopingTermLift_one H P Q hP hi hB hinc hder n w)

private theorem absoluteCoinvariantMap_boundary (n : ℕ) (xs : Fin (n + 1) → g) (v : Y.V) :
    q n (L n (boundary envelopingChainAction b n
      (exteriorPower.ιMulti ℂ (n + 1) xs ⊗ₜ[ℂ] (1 : U))) ⊗ₜ[ℂ] v) =
    F n (boundary Y.action.toLinearMap b n (exteriorPower.ιMulti ℂ (n + 1) xs ⊗ₜ[ℂ] v)) := by
  let S := TensorProduct.curry ((q n).comp ((L n).rTensor Y.V))
  refine envelopingBoundary_evaluation Y.action.toLinearMap b (fun x y ↦ (lie_skew y x).symm)
    S (F n) (fun _ _ ↦ rfl) ?_ xs v
  intro x w y
  let z := L n (w ⊗ₜ[ℂ] (1 : U))
  change q n (L n (w ⊗ₜ[ℂ] ι x) ⊗ₜ[ℂ] y) = - q n (z ⊗ₜ[ℂ] Y.action x y)
  rw [envelopingTermLift_ι]
  have h : q n ((T n).action x (z ⊗ₜ[ℂ] y)) = 0 :=
    (morphism_intertwines (coinvariantProjection (T n))).1 x (z ⊗ₜ[ℂ] y)
  erw [tensorProduct_action_tmul, map_add] at h
  exact eq_neg_iff_add_eq_zero.mpr h

/-- The complex obtained by tensoring the standard relative projective complex
with a coefficient and taking simultaneous coinvariants. -/
def relativePairTensorCoinvariantComplex : ChainComplex (ModuleCat.{u} ℂ) ℕ :=
  (((tensorRight Y hB) ⋙ coinvariantFunctor P).mapHomologicalComplex (.down ℕ)).obj K

local notation "Rpair" => relativePairTensorCoinvariantComplex H P Q hP hi hB hinc hder Y

private theorem relativePairTensorCoinvariantComplex_boundary (n : ℕ) (w : Chains g U (n + 1)) (v : Y.V) :
    ((Rpair).d (n + 1) n).hom (q (n + 1) (L (n + 1) w ⊗ₜ[ℂ] v)) =
      q n (L n (boundary envelopingChainAction b n w) ⊗ₜ[ℂ] v) := by
  have h : (K).d (n + 1) n = D n := ChainComplex.of_d I D n
  change ((coinvariantFunctor P).map ((tensorRight Y hB).map ((K).d (n + 1) n))).hom
    (q (n + 1) (L (n + 1) w ⊗ₜ[ℂ] v)) = _
  rw [h]
  let f := (tensorRight Y hB).map (D n)
  have e : ((coinvariantFunctor P).map f).hom (q (n + 1) (L (n + 1) w ⊗ₜ[ℂ] v)) =
      q n (linearMap (D n) (L (n + 1) w) ⊗ₜ[ℂ] v) :=
    coinvariantFunctor_map_mkQ f (L (n + 1) w ⊗ₜ[ℂ] v)
  exact e.trans (congrArg (fun z : (I n).V ↦ q n (z ⊗ₜ[ℂ] v))
    (envelopingTermLift_boundary H P Q hP hi hB hinc hder n w))

/-- The absolute chain boundary gives the differential on the tensored projective terms
after passing to simultaneous coinvariants. -/
theorem relativePairTensorCoinvariantMap_boundary (n : ℕ) (w : Chains g Y.V (n + 1)) :
    ((Rpair).d (n + 1) n).hom (F (n + 1) w) = F n (boundary Y.action.toLinearMap b n w) := by
  have h : ((Rpair).d (n + 1) n).hom.comp (F (n + 1)) =
      (F n).comp (boundary Y.action.toLinearMap b n) := by
    apply chainMap_ext
    intro xs v
    let z := exteriorPower.ιMulti ℂ (n + 1) xs
    change ((Rpair).d (n + 1) n).hom (q (n + 1) (L (n + 1) (z ⊗ₜ[ℂ] (1 : U)) ⊗ₜ[ℂ] v)) =
      F n (boundary Y.action.toLinearMap b n (z ⊗ₜ[ℂ] v))
    rw [relativePairTensorCoinvariantComplex_boundary]
    exact absoluteCoinvariantMap_boundary H P Q hP hi hB hinc hder Y n xs v
  exact DFunLike.congr_fun h w

end ClassicalFPP.LieCochain
