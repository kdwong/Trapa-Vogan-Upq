import ClassicalFPP.LieRestrictionTensor
import SharedGK.CharacterTwists.Characters

noncomputable section
open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

/-- A character trivial on the compact group preserves the compact coaction. -/
theorem twist_coaction_of_compact_value_one {C k : Type u}
    [CommRing C] [HopfAlgebra ℂ C] [LieRing k] [LieAlgebra ℂ k]
    {Q : GKCoordinates C k} [Q.Presentation] (ζ : PairCharacter Q) (X : Representations.{u} Q)
    (hζ : (ζ.value : C) = 1) :
    (pairCharacterTwist ζ X).coaction = X.coaction := by
  have hshift : RationalComodule.shift X.V (1 : C) = LinearMap.id := by
    apply TensorProduct.ext'
    intro x c
    change x ⊗ₜ[ℂ] (c * 1) = x ⊗ₜ[ℂ] c
    rw [mul_one]
  apply TauCeti.Comodule.ext
  change (pairCharacterTwist ζ X).coact = X.coact
  rw [pairCharacterTwist_coact]
  rw [hζ, hshift, LinearMap.id_comp]

private theorem twist_coaction_heq {C m : Type u} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing m] [LieAlgebra ℂ m] {Q : GKCoordinates C m} [s : Q.Presentation]
    (ξ : PairCharacter Q) (X : Representations.{u} Q) (hξ : (ξ.value : C) = 1) :
    HEq (Representations.coaction (P := Q) (R := s) (pairCharacterTwist ξ X))
        (Representations.coaction (P := Q) (R := s) X) :=
  heq_of_eq (twist_coaction_of_compact_value_one ξ X hξ)

private theorem restrict_coaction_heq {C k m : Type u} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing k] [LieAlgebra ℂ k] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates C k} [r : P.Presentation] {Q : GKCoordinates C m} [s : Q.Presentation]
    (j : m →ₗ⁅ℂ⁆ k) (hj : j.comp Q.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor C).comp Q.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (X : Representations.{u} P) :
    HEq (Representations.coaction (P := Q) (R := s)
      ((Representations.restrictLieFunctor (P := P) (Q := Q) j hj ha).obj X))
      (Representations.coaction (P := P) (R := r) X) :=
  heq_of_eq (Representations.restrictLieFunctor_coaction (P := P) (Q := Q) j hj ha X)

/-- Restriction of the Lie action and two characters trivial on the
compact group preserve the initial compact coaction. -/
theorem fibre_coaction {C k m : Type u} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing k] [LieAlgebra ℂ k] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates C k} [r : P.Presentation] {Q : GKCoordinates C m} [s : Q.Presentation]
    (j : m →ₗ⁅ℂ⁆ k) (hj : j.comp Q.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor C).comp Q.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (δ ξ : PairCharacter Q) (hδ : (δ.value : C) = 1) (hξ : (ξ.value : C) = 1)
    (X : Representations.{u} P) :
    HEq (Representations.coaction (P := Q) (R := s) (pairCharacterTwist ξ
      (pairCharacterTwist δ ((Representations.restrictLieFunctor (P := P) (Q := Q) j hj ha).obj X))))
      (Representations.coaction (P := P) (R := r) X) := by
  let Y := (Representations.restrictLieFunctor (P := P) (Q := Q) j hj ha).obj X
  let Z := pairCharacterTwist δ Y
  have e₁ := twist_coaction_heq (Q := Q) ξ Z hξ
  have e₂ := twist_coaction_heq (Q := Q) δ Y hδ
  have e₃ := restrict_coaction_heq (P := P) (Q := Q) j hj ha X
  exact e₁.trans (e₂.trans e₃)

end ClassicalFPP.OrdinaryInduction.NormalizedData
