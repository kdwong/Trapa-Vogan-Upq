import ClassicalFPP.CompactLieHermitianConjugation
import ClassicalFPP.CohomologicalBottomLayerMap
import ClassicalFPP.RationalHermitianForm

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations.InvariantHermitianForm

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {γ : PairConjugation P}
  {X Y : Representations.{u} P}

/-- The morphism represented by an invariant Hermitian form. -/
def toDualMorphism (H : X.InvariantHermitianForm γ) (hB : AlgebraicPointsSeparate B)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) : X ⟶ restrictedHermitianDual X γ hB hP :=
  formToRestrictedHermitianDual X γ hB hP H.toForm H.lieInvariant H.compactInvariant

@[simp] theorem toDualMorphism_evaluation (H : X.InvariantHermitianForm γ)
    (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (v w : X.V) :
    restrictedHermitianEvaluation X γ hB hP (linearMap (H.toDualMorphism hB hP) w) v = H.toForm v w :=
  formToRestrictedHermitianDual_evaluation X γ hB hP H.toForm H.lieInvariant H.compactInvariant v w

/-- Pulling back an invariant Hermitian form along a pair morphism preserves invariance. -/
def pullback (H : Y.InvariantHermitianForm γ) (f : X ⟶ Y) :
    X.InvariantHermitianForm γ where
  toForm := (H.toForm.comp (linearMap f)).compl₂ (linearMap f)
  hermitian := ⟨fun v w ↦ H.hermitian.eq (linearMap f v) (linearMap f w)⟩
  lieInvariant x v w := by
    have hv : linearMap f (X.action x v) = Y.action x (linearMap f v) :=
      (morphism_intertwines f).1 x v
    have hw : linearMap f (X.action (γ.lie x) w) = Y.action (γ.lie x) (linearMap f w) :=
      (morphism_intertwines f).1 (γ.lie x) w
    change H.toForm (linearMap f (X.action x v)) (linearMap f w) =
      H.toForm (linearMap f v) (linearMap f (-X.action (γ.lie x) w))
    rw [hv, map_neg, hw]
    exact H.lieInvariant x (linearMap f v) (linearMap f w)
  compactInvariant p v w := by
    change H.toForm (linearMap f (atPoint (γ.coordinate.point p).ofConv X.coaction v))
      (linearMap f (atPoint p.ofConv X.coaction w)) = H.toForm (linearMap f v) (linearMap f w)
    rw [← atPoint_natural (γ.coordinate.point p).ofConv (linearMap f) (morphism_intertwines f).2.symm v,
      ← atPoint_natural p.ofConv (linearMap f) (morphism_intertwines f).2.symm w]
    exact H.compactInvariant p (linearMap f v) (linearMap f w)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
theorem toDualMorphism_pullback (H : Y.InvariantHermitianForm γ) (f : X ⟶ Y)
    (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    (H.pullback f).toDualMorphism hB hP =
      f ≫ H.toDualMorphism hB hP ≫ (restrictedHermitianDualFunctor γ hB hP).map f.op := by
  apply hom_ext
  apply LinearMap.ext
  intro w
  apply restrictedHermitianEvaluation_injective X γ hB hP
  apply LinearMap.ext
  intro v
  change restrictedHermitianEvaluation X γ hB hP
      (linearMap ((H.pullback f).toDualMorphism hB hP) w) v =
    restrictedHermitianEvaluation X γ hB hP
      (linearMap ((restrictedHermitianDualFunctor γ hB hP).map f.op)
        (linearMap (H.toDualMorphism hB hP) (linearMap f w))) v
  rw [toDualMorphism_evaluation, restrictedHermitianDualFunctor_evaluation, toDualMorphism_evaluation]
  rfl

section Restriction

variable {k : Type u} [LieRing k] [LieAlgebra ℂ k] {K : GKCoordinates B k} [K.Presentation]
  (i : k →ₗ⁅ℂ⁆ g) (hi : Function.Injective i)
  (ht : i.comp K.inclusion = P.inclusion)
  (ha : (i.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)
  (c : k ≃ₛₗ[starRingEnd ℂ] k) (hc : ∀ x, i (c x) = γ.lie (i x))

local notation "Res" => restrictLieFunctor i ht ha
local notation "γK" => PairConjugation.restrictLie γ i hi ht ha c hc

/-- An invariant Hermitian form stays invariant upon restriction of the Lie algebra. -/
def restrictLie (H : X.InvariantHermitianForm γ) : ((Res).obj X).InvariantHermitianForm (γK) where
  toForm := H.toForm
  hermitian := H.hermitian
  lieInvariant x v w := by
    change H.toForm (X.action (i x) v) w = H.toForm v (-X.action (i (c x)) w)
    rw [hc]
    exact H.lieInvariant (i x) v w
  compactInvariant p v w := by
    rw [show ((Res).obj X).coaction = X.coaction from inflate_coaction i ht ha X]
    exact H.compactInvariant p v w

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
theorem toDualMorphism_restrictLie (H : X.InvariantHermitianForm γ)
    (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hK : EnvelopingCoaction.PreservesBracket K.adjoint) :
    (H.restrictLie i hi ht ha c hc).toDualMorphism hB hK =
      (Res).map (H.toDualMorphism hB hP) ≫
        (restrictedHermitianDual_restrictLieNatIso γ i hi ht ha c hc hB hP hK).hom.app (Opposite.op X) := by
  let e := restrictedHermitianDual_restrictLieNatIso γ i hi ht ha c hc hB hP hK
  apply hom_ext
  apply LinearMap.ext
  intro w
  apply restrictedHermitianEvaluation_injective ((Res).obj X) (γK) hB hK
  apply LinearMap.ext
  intro v
  change restrictedHermitianEvaluation ((Res).obj X) (γK) hB hK
      (linearMap ((H.restrictLie i hi ht ha c hc).toDualMorphism hB hK) w) v =
    restrictedHermitianEvaluation ((Res).obj X) (γK) hB hK
      (linearMap (e.hom.app (Opposite.op X)) (linearMap (H.toDualMorphism hB hP) w)) v
  rw [toDualMorphism_evaluation, restrictedHermitianDual_restrictLieNatIso_evaluation,
    toDualMorphism_evaluation]
  rfl

end Restriction

end ClassicalFPP.Representations.InvariantHermitianForm

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups Representations
open scoped TensorProduct

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (Z : Representations.{u} Q.leviPair)
  (hP : P.AdjointDefinedOverReal)

local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "U" => Q.oppositeInducedCompactSubmodule hC Z
local notation "γA" => Q.ambientPairConjugation hP
local notation "γM" => Q.compactLieAtLeviGroupConjugation hC hP
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "ht" => Q.compactLieAtLeviGroup_inclusion hC
local notation "ha" => Q.compactLieAtLeviGroup_adjoint hC
local notation "R" => restrictLieFunctor P.k.incl (ht) (ha)

/-- The opposite invariant form restricted to the compactly generated submodule. -/
def oppositeInducedCompactHermitianForm (H : (I).InvariantHermitianForm (γA)) :
    (U).asGK.InvariantHermitianForm (γM) :=
  (H.restrictLie P.k.incl Subtype.val_injective (ht) (ha) P.compactLieConjugation (fun _ ↦ rfl)).pullback
    (ofMap (U).inclusion (U).inclusion_intertwines)

set_option maxHeartbeats 1150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The form on the bottom-layer coefficient is the pullback of the restricted
ambient form, via the evaluation-preserving duality comparison. -/
theorem oppositeInducedCompactHermitianForm_toDualMorphism
    (hB : AlgebraicPointsSeparate B) (H : (I).InvariantHermitianForm (γA)) :
    let i : (U).asGK ⟶ (R).obj (I) := ofMap (U).inclusion (U).inclusion_intertwines
    let e := restrictedHermitianDual_restrictLieNatIso (γA) P.k.incl Subtype.val_injective
      (ht) (ha) P.compactLieConjugation (fun _ ↦ rfl) hB Q.ambient_preservesBracket (hM)
    (Q.oppositeInducedCompactHermitianForm hC Z hP H).toDualMorphism hB (hM) =
      i ≫ (R).map (H.toDualMorphism hB Q.ambient_preservesBracket) ≫ e.hom.app (Opposite.op (I)) ≫
        (restrictedHermitianDualFunctor (γM) hB (hM)).map i.op := by
  intro i e
  unfold oppositeInducedCompactHermitianForm
  rw [InvariantHermitianForm.toDualMorphism_pullback,
    InvariantHermitianForm.toDualMorphism_restrictLie (hP := Q.ambient_preservesBracket)]
  simp only [i, e, Category.assoc]

end ClassicalFPP.ProperThetaStableParabolic
