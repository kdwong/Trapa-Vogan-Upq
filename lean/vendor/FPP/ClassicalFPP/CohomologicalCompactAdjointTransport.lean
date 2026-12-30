import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.CompactAdjointNaturality
import ClassicalFPP.ZuckermanLieRestrictionAdjoint
import ClassicalFPP.BernsteinLieRestrictionTensor
import ClassicalFPP.BernsteinCurriedAdjointAction
import ClassicalFPP.CompactBernsteinComparison

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups WithConv
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open ClassicalFPP.PairHecke
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "r" => Q.compactPairRestriction
local notation "s" => Q.compactLiePairRestriction hC
local notation "hp" => P.compactLiePair_adjoint hC
local notation "hq" => Q.compactLieAtLeviGroup_adjoint hC
local notation "ip" => P.compactLiePair_inclusion hC
local notation "iq" => Q.compactLieAtLeviGroup_inclusion hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "dp" => P.adjoint_differential
local notation "dq" => Q.ambient_adjoint_differential
local notation "ResK" => restrictLieFunctor P.k.incl (ip) (hp)
local notation "ResM" => restrictLieFunctor P.k.incl (iq) (hq)
local notation "U" => adjointModule P.pairCoordinates P.preservesBracket (dp)
local notation "Uₖ" => CategoryTheory.Functor.obj (ResK) (U)
local notation "U₀" => restrictCompact (r) (U)
local notation "Uₖ₀" => restrictCompact (s) (Uₖ)

local instance cohomologicalAdjointFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ 𝔤)
local instance cohomologicalRestrictedAdjointFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ 𝔤)
local instance cohomologicalCompactAdjointFinite : FiniteDimensional ℂ (Uₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ 𝔤)
local instance cohomologicalCompactRestrictedAdjointFinite : FiniteDimensional ℂ (Uₖ₀).V :=
  inferInstanceAs (FiniteDimensional ℂ 𝔤)

local notation "ν" => transposeTensorEvaluation hB (U₀)
  (restrictedAdjointAction (r) P.preservesBracket (dp) hB)
local notation "eC" => zuckermanLieRestrictionCoefficientIso P.k (r) (s) rfl hB (hp) (hq) (ip) (iq) (U)
local notation "G" => tensorRight (finiteDualModule hB (Uₖ₀)) hB

/-- The transpose of the inducing Lie algebra action after compact Lie restriction. -/
def cohomologicalCompactAdjointCoefficient (X : Representations.{u} Q.ambientPair) :
    (ResM).obj X ⟶ (G).obj ((ResM).obj X) :=
  (ResM).map ((ν).app X) ≫ (eC).hom.app X

local notation "RΓ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "RΓₖ" => zuckermanDerived (hK) (hM) Q.restriction.toCoalgHom.toLinearMap
local notation "eR" => Q.zuckermanDerived_compactLieIso hC hB
local notation "a" => compactHom_adjointAction (P.compactLiePair_full hC) P.k.incl
  (ip) (hp) P.preservesBracket (dp) hC
local notation "Iₖ" => zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket (hq) (iq) (dq)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact Lie comparison transports ambient Zuckerman evaluation to
the compact derived image of the inducing coefficient transpose. -/
theorem zuckermanCompactLie_adjointAction (X : Representations.{u} Q.ambientPair)
    (I : CategoryTheory.InjectiveResolution X) (n : ℕ) (T : Representations.{u} (KPair))
    (f : T ⟶ (ResK).obj (((RΓ) n).obj X)) :
    (a) f ≫ ((eR) n).hom.app X =
      (tensorRightHomIso hC T (Uₖ)).inv.app (((RΓₖ) n).obj ((ResM).obj X))
        (f ≫ ((eR) n).hom.app X ≫
          ((RΓₖ) n).map (Q.cohomologicalCompactAdjointCoefficient hC hB X) ≫
          (zuckermanDerivedTensorDualIsoObj (s) hC hB (Uₖ) (hK) (hM) ((ResM).obj X)
            ((Iₖ) X I) n).inv) := by
  let Z := ((RΓ) n).obj X
  let Zₖ := ((RΓₖ) n).obj ((ResM).obj X)
  let e := ((eR) n).hom.app X
  let p := zuckermanDerivedTensorDualIsoObj (s) hC hB (Uₖ) (hK) (hM) ((ResM).obj X)
    ((Iₖ) X I) n
  let b := ((RΓₖ) n).map (Q.cohomologicalCompactAdjointCoefficient hC hB X)
  exact compactHomAdjointAction_transport (P.compactLiePair_full hC) P.k.incl (ip) (hp)
    P.preservesBracket (dp) hC T Z Zₖ _ e p b
    (zuckermanDerivedLieRestriction_adjoint P.k (r) (s) rfl hC hB P.preservesBracket
      Q.ambient_preservesBracket (hp) (hq) (ip) (iq) (dp) (dq) (hK) (hM) X I n) f

section Bernstein

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

private abbrev adjointAmbientBernstein (n : ℕ) :
    Representations.{u} Q.ambientPair ⥤ Representations.{u} P.pairCoordinates :=
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  bernsteinDerived D hD hDfin S hS hSfin (r) P.preservesBracket Q.ambient_preservesBracket n

local notation "BΓ" => adjointAmbientBernstein Q D hD hDfin S hS hSfin
local notation "BΓₖ" => bernsteinDerived D hD hDfin S hS hSfin (s) (hK) (hM)
local notation "eB" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB l hl h₁

/-- A projective coefficient resolution restricts to a projective resolution
for the compact Lie algebra. -/
def cohomologicalCompactProjectiveResolution (X : Representations.{u} Q.ambientPair)
    (J : ProjectiveResolution X) : ProjectiveResolution ((ResM).obj X) := by
  let _ : (ResM).PreservesHomology :=
    restrictLie_preservesHomology P.k Q.ambientPair (MPair) Q.ambient_preservesBracket (hq) (iq) (dq)
  let _ : (ResM).PreservesProjectiveObjects :=
    Q.restrictLeviToCompactLie_preservesProjectiveObjects hC hB l hl h₁
  exact (ResM).mapProjectiveResolution J

local notation "Jₖ" => cohomologicalCompactProjectiveResolution Q hC hB l hl h₁

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact Lie comparison transports ambient Bernstein evaluation to
the compact derived image of the same inducing coefficient transpose. -/
theorem bernsteinCompactLie_adjointAction (X : Representations.{u} Q.ambientPair)
    (J : ProjectiveResolution X) (n : ℕ) (T : Representations.{u} (KPair))
    (f : T ⟶ (ResK).obj (((BΓ) n).obj X)) :
    let _ : EnoughProjectives (Representations.{u} (MPair)) := PairHecke.enoughProjectives S hS hSfin (hM)
    (a) f ≫ ((eB) n).hom.app X =
      (tensorRightHomIso hC T (Uₖ)).inv.app (((BΓₖ) n).obj ((ResM).obj X))
        (f ≫ ((eB) n).hom.app X ≫
          ((BΓₖ) n).map (Q.cohomologicalCompactAdjointCoefficient hC hB X) ≫
          (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin (s) (hK) (hM)
            i₀ h₀ hC hB (Uₖ) ((Jₖ) X J) n).inv) := by
  intro _
  let _ : EnoughProjectives (Representations.{u} Q.ambientPair) :=
    PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  let _ : EnoughProjectives (Representations.{u} (MPair)) := PairHecke.enoughProjectives S hS hSfin (hM)
  let _ : (ResK).PreservesHomology :=
    restrictLie_preservesHomology P.k P.pairCoordinates (KPair) P.preservesBracket (hp) (ip) (dp)
  let _ : (ResM).PreservesHomology :=
    restrictLie_preservesHomology P.k Q.ambientPair (MPair) Q.ambient_preservesBracket (hq) (iq) (dq)
  let _ : (ResM).PreservesProjectiveObjects :=
    Q.restrictLeviToCompactLie_preservesProjectiveObjects hC hB l hl h₁
  let Z := ((BΓ) n).obj X
  let Zₖ := ((BΓₖ) n).obj ((ResM).obj X)
  let e := ((eB) n).hom.app X
  let p := bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin (s) (hK) (hM)
    i₀ h₀ hC hB (Uₖ) ((Jₖ) X J) n
  let b := ((BΓₖ) n).map (Q.cohomologicalCompactAdjointCoefficient hC hB X)
  let μ := adjointActionCurried P.pairCoordinates P.preservesBracket (dp) hC
  let hc := P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket (dp)
    (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤))
  have ht := bernsteinDerivedLieRestrictionContragredient_transport D hD hDfin S hS hSfin
    P.k (r) (s) rfl P.preservesBracket Q.ambient_preservesBracket (hK) (hM)
    (hp) (hq) (ip) (iq) hC hB (dp) hc i₀ h₀ (U) X J n ((ν).app X) (μ.app Z)
    (bernsteinDerived_adjointAction_curried D hD hDfin S hS hSfin (r)
      P.preservesBracket Q.ambient_preservesBracket i₀ h₀ (dp) hC hB J n)
  exact compactHomAdjointAction_transport (P.compactLiePair_full hC) P.k.incl (ip) (hp)
    P.preservesBracket (dp) hC T Z Zₖ _ e p b ht f

end Bernstein

end ClassicalFPP.ProperThetaStableParabolic
