import ClassicalFPP.AdjointPairAction
import ClassicalFPP.FixedEnvelopingLieRestriction
import ClassicalFPP.InvariantEnvelopingMultiplicity

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section Restriction

variable {A h g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing h] [LieAlgebra ℂ h] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {K : GKCoordinates A h} [K.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" X => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)

/-- Evaluation of a family of enveloping operators intertwines both actions
whenever its Lie derivative is the commutator and the compact action is
equivariant. The equality on the generators specifies the Lie action on Y. -/
private def familyEvaluation (j : h →ₗ⁅ℂ⁆ g)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : Representations.{u} K) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι (j y) : U) * e t - e t * ι (j y))
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (Y : Representations.{u} K) (r : U →ₐ[ℂ] Module.End ℂ Y.V)
    (hr : ∀ y, r (ι (j y)) = Y.action y)
    (hc : ∀ (p : A →ₐ[ℂ] ℂ) (a : U) (v : Y.V),
      atPoint p Y.coaction (r a v) =
        r (atPoint p (EnvelopingCoaction.comodule P.adjoint hP) a) (atPoint p Y.coaction v)) :
    tensorProduct Y E hA ⟶ Y := by
  let L : Y.V ⊗[ℂ] E.V →ₗ[ℂ] Y.V := TensorProduct.lift (LinearMap.flip (r.toLinearMap.comp e))
  have hL (v : Y.V) (t : E.V) : L (v ⊗ₜ[ℂ] t) = r (e t) v := rfl
  refine ofMap L ⟨?_, ?_⟩
  · intro y z
    have h : L.comp ((tensorProduct Y E hA).action y) = (Y.action y).comp L := by
      apply TensorProduct.ext'
      intro v t
      change L ((tensorProduct Y E hA).action y (v ⊗ₜ[ℂ] t)) =
        Y.action y (L (v ⊗ₜ[ℂ] t))
      rw [tensorProduct_action_tmul, map_add L, hL, hL, hL, he, map_sub, map_mul, map_mul, hr]
      change r (e t) (Y.action y v) + (Y.action y (r (e t) v) - r (e t) (Y.action y v)) = _
      abel
    exact LinearMap.congr_fun h z
  · symm
    apply colinear_of_algebraicPoints hA
    intro p z
    have h : L.comp (atPoint p (tensorProduct Y E hA).coaction) =
        (atPoint p Y.coaction).comp L := by
      apply TensorProduct.ext'
      intro v t
      let _ := Y.coaction
      let _ := E.coaction
      rw [tensorProduct_coaction]
      change L (atPoint p (tensor ℂ A Y.V E.V) (v ⊗ₜ[ℂ] t)) =
        atPoint p Y.coaction (L (v ⊗ₜ[ℂ] t))
      rw [atPoint_tensor, hL, hL, hp]
      exact (hc p (e t) v).symm
    exact LinearMap.congr_fun h z

/-- Evaluation of a compact coefficient of enveloping operators on an
ambient joint module after restriction to the compact Lie algebra. -/
def envelopingActionAlong
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp K.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp K.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : Representations.{u} K) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι (j y) : U) * e t - e t * ι (j y))
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (X : Representations.{u} P) :
    let R := restrictLieFunctor j hj ha
    tensorProduct (R.obj X) E hA ⟶ R.obj X := by
  let R := restrictLieFunctor j hj ha
  refine familyEvaluation (P := P) (K := K) j hP hA E e he hp (R.obj X) (ρ X)
    (fun y ↦ UniversalEnvelopingAlgebra.lift_ι_apply ℂ X.action (j y)) ?_
  have hc : (R.obj X).coaction = X.coaction := inflate_coaction j hj ha X
  intro p a v
  rw [hc]
  exact atPoint_envelopingAction X hP p a v

@[simp] theorem envelopingActionAlong_apply
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp K.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp K.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : Representations.{u} K) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι (j y) : U) * e t - e t * ι (j y))
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (X : Representations.{u} P) (v : X.V) (t : E.V) :
    linearMap (envelopingActionAlong j hj ha hP hA E e he hp X) (v ⊗ₜ[ℂ] t) =
      (ρ X) (e t) v := rfl

/-- Compact evaluation of enveloping operators is natural in the ambient
joint module. -/
def envelopingActionAlongNatTrans
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp K.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp K.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : Representations.{u} K) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι (j y) : U) * e t - e t * ι (j y))
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    :
    restrictLieFunctor j hj ha ⋙ tensorRight E hA ⟶ restrictLieFunctor j hj ha where
  app := envelopingActionAlong j hj ha hP hA E e he hp
  naturality {X Y} f := by
    apply hom_ext
    apply TensorProduct.ext'
    intro v t
    change (ρ Y) (e t) (linearMap f v) = linearMap f ((ρ X) (e t) v)
    exact (enveloping_action_natural (linearMap f) (morphism_intertwines f).1 (e t) v).symm



end Restriction

section SamePair

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" X => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)

private def envelopingEvaluationMap
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : Representations.{u} P) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι y : U) * e t - e t * ι y)
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (X : Representations.{u} P) :
    tensorProduct X E hA ⟶ X := by
  exact familyEvaluation (P := P) (K := P) LieHom.id hP hA E e he hp X (ρ X)
    (fun y ↦ UniversalEnvelopingAlgebra.lift_ι_apply ℂ X.action y)
    (atPoint_envelopingAction X hP)

/-- Evaluation of a rational family of enveloping operators is a natural
transformation of functors on the ambient algebraic pair. -/
def envelopingEvaluation
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : Representations.{u} P) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι y : U) * e t - e t * ι y)
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    : tensorRight E hA ⟶ 𝟭 (Representations.{u} P) where
  app := envelopingEvaluationMap (hP := hP) (hA := hA) (E := E) (e := e) (he := he) (hp := hp)
  naturality {X Y} f := by
    apply hom_ext
    apply TensorProduct.ext'
    intro v t
    exact (enveloping_action_natural (linearMap f) (morphism_intertwines f).1 (e t) v).symm

@[simp] theorem envelopingEvaluation_apply
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : Representations.{u} P) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι y : U) * e t - e t * ι y)
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (X : Representations.{u} P) (v : X.V) (t : E.V) :
    linearMap ((envelopingEvaluation (hP := hP) (hA := hA) (E := E) (e := e)
      (he := he) (hp := hp)).app X) (v ⊗ₜ[ℂ] t) = (ρ X) (e t) v :=
  rfl

end SamePair

end ClassicalFPP.Representations
