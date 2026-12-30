import ClassicalFPP.OrdinaryNormalizedData

/-! Evaluation of normalized ordinary algebraic induction on the inducing fibre. -/

noncomputable section

open CategoryTheory TauCeti.Comodule

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L)

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "M" => (RationalCoinduction.lieCoinductionFunctor N.parabolicData.parabolic
    N.parabolicData.ambientPair N.parabolicData.parabolicPair N.parabolicData.ambient_bracket
    N.parabolicData.parabolic_adjoint N.parabolicData.parabolic_inclusion).obj W
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

private def coefficientEvaluation : (M).V →ₗ[ℂ] Z.V :=
  RationalCoinduction.evaluation.{u, u, u} N.parabolicData.parabolic (W)
    N.parabolicData.ambient_bracket

private theorem coefficientEvaluation_action (X : N.parabolicData.parabolic) (f : (M).V) :
    N.coefficientEvaluation χ Z ((M).action X.val f) =
      (W).action X (N.coefficientEvaluation χ Z f) :=
  (RationalCoinduction.evaluation_isCounit.{u, u, u} N.parabolicData.parabolic (W)
    N.parabolicData.ambient_bracket).1.1 X f

/-- Evaluation into the inducing fibre is the composite of compact
restriction at the identity and evaluation at the unit of the
parabolic coinduced module. -/
def parameterEvaluation : ((N.parameterFunctor χ hP).obj Z).V →ₗ[ℂ] Z.V :=
  let e₁ : ((N.parameterFunctor χ hP).obj Z).V →ₗ[ℂ] (M).V := (M).zuckermanCounit hP (r)
  (N.coefficientEvaluation χ Z).comp e₁

/-- The ordinary induction functor evaluates an induced morphism as
the given morphism of inducing coefficients. -/
theorem parameterEvaluation_map {Z' : Representations.{u} L} (f : Z ⟶ Z') :
    (N.parameterEvaluation hP χ Z').comp (Representations.linearMap ((N.parameterFunctor χ hP).map f)) =
      (Representations.linearMap f).comp (N.parameterEvaluation hP χ Z) := by
  let W' := pairCharacterTwist χ (N.inflationFunctor.obj Z')
  let C := RationalCoinduction.lieCoinductionFunctor N.parabolicData.parabolic
    N.parabolicData.ambientPair N.parabolicData.parabolicPair N.parabolicData.ambient_bracket
    N.parabolicData.parabolic_adjoint N.parabolicData.parabolic_inclusion
  let a : W ⟶ W' := (characterTwistFunctor χ).map (N.inflationFunctor.map f)
  let b := C.map a
  have hb : (N.coefficientEvaluation χ Z').comp (Representations.linearMap b) =
      (Representations.linearMap f).comp (N.coefficientEvaluation χ Z) :=
    RationalCoinduction.lieCoinduction_map_counit
      N.parabolicData.parabolic N.parabolicData.ambientPair
      N.parabolicData.parabolicPair N.parabolicData.ambient_bracket
      N.parabolicData.parabolic_adjoint N.parabolicData.parabolic_inclusion a
  have hz := Representations.IsZuckerman.counit_map
    (Representations.isZuckerman_zuckermanModule (M) hP (r))
    (Representations.isZuckerman_zuckermanModule (C.obj W') hP (r)) b
  apply LinearMap.ext
  intro x
  change N.coefficientEvaluation χ Z'
      ((C.obj W').zuckermanCounit hP (r) (Representations.linearMap ((N.parameterFunctor χ hP).map f) x)) =
    Representations.linearMap f (N.coefficientEvaluation χ Z ((M).zuckermanCounit hP (r) x))
  rw [show (C.obj W').zuckermanCounit hP (r) (Representations.linearMap ((N.parameterFunctor χ hP).map f) x) =
      Representations.linearMap b ((M).zuckermanCounit hP (r) x) from LinearMap.congr_fun hz x]
  exact LinearMap.congr_fun hb ((M).zuckermanCounit hP (r) x)

/-- The half-density and the continuous character contribute the two
scalar terms in evaluation at the identity. The remaining term is the
action of the parabolic projection on the inducing fibre. -/
theorem parameterFibre_action (X : N.parabolicData.parabolic) (z : Z.V) :
    (W).action X z = Z.action (N.parabolicData.projection X) z +
      (N.halfDensity.differential X + χ.differential X) • z := by
  rw [pairCharacterTwist_action]
  let I := (Representations.restrictLieFunctor N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint).obj Z
  have hI : (show Z.V from (pairCharacterTwist N.halfDensity I).action X z) =
      Z.action (N.parabolicData.projection X) z + N.halfDensity.differential X • z :=
    pairCharacterTwist_action N.halfDensity I X z
  change (show Z.V from (pairCharacterTwist N.halfDensity I).action X z) +
    χ.differential X • z = _
  rw [hI, add_smul, add_assoc]

/-- The normalized parabolic action commutes with evaluation into the
inducing fibre. -/
theorem parameterEvaluation_action (X : N.parabolicData.parabolic)
    (f : ((N.parameterFunctor χ hP).obj Z).V) :
    N.parameterEvaluation hP χ Z (((N.parameterFunctor χ hP).obj Z).action X.val f) =
      Z.action (N.parabolicData.projection X) (N.parameterEvaluation hP χ Z f) +
        (N.halfDensity.differential X + χ.differential X) • N.parameterEvaluation hP χ Z f := by
  let e₁ := (M).zuckermanCounit hP (r)
  let e₂ := N.coefficientEvaluation χ Z
  have h₁ : e₁ (((N.parameterFunctor χ hP).obj Z).action X.val f) =
      (M).action X.val (e₁ f) :=
    (Representations.isZuckerman_zuckermanModule (M) hP (r)).1.1 X.val f
  have h₂ : e₂ ((M).action X.val (e₁ f)) = (W).action X (e₂ (e₁ f)) :=
    N.coefficientEvaluation_action χ Z X (e₁ f)
  change e₂ (e₁ (((N.parameterFunctor χ hP).obj Z).action X.val f)) = _
  rw [h₁, h₂]
  exact N.parameterFibre_action χ Z X (e₂ (e₁ f))

/-- For two vectors with the same evaluation in the inducing fibre,
the difference between their evaluated Lie actions is exactly the
difference of the continuous differentials. -/
theorem parameterEvaluation_action_sub
    {χ₁ χ₂ : PairCharacter N.parabolicData.parabolicPair}
    (X : N.parabolicData.parabolic)
    (f₁ : ((N.parameterFunctor χ₁ hP).obj Z).V)
    (f₂ : ((N.parameterFunctor χ₂ hP).obj Z).V)
    (he : N.parameterEvaluation hP χ₁ Z f₁ = N.parameterEvaluation hP χ₂ Z f₂) :
    N.parameterEvaluation hP χ₂ Z (((N.parameterFunctor χ₂ hP).obj Z).action X.val f₂) -
      N.parameterEvaluation hP χ₁ Z (((N.parameterFunctor χ₁ hP).obj Z).action X.val f₁) =
        (χ₂.differential X - χ₁.differential X) • N.parameterEvaluation hP χ₁ Z f₁ := by
  rw [N.parameterEvaluation_action, N.parameterEvaluation_action, ← he, sub_smul, add_smul, add_smul]
  abel

/-- If the compact and parabolic tangent spaces span the ambient Lie
algebra, an extension of the split differential that vanishes on the
compact tangent determines the difference of the evaluated actions.
The two vectors are compared by their inducing-fibre evaluation and
their evaluated compact infinitesimal actions. -/
theorem parameterEvaluation_action_sub_of_span
    {χ₁ χ₂ : PairCharacter N.parabolicData.parabolicPair}
    (f₁ : ((N.parameterFunctor χ₁ hP).obj Z).V)
    (f₂ : ((N.parameterFunctor χ₂ hP).obj Z).V)
    (he : N.parameterEvaluation hP χ₁ Z f₁ = N.parameterEvaluation hP χ₂ Z f₂)
    (ζ : Module.Dual ℂ g)
    (hparabolic : ∀ X : N.parabolicData.parabolic,
      χ₂.differential X - χ₁.differential X = ζ X.val)
    (hζ : ∀ D, ζ (P.inclusion D) = 0)
    (hcompact : ∀ D, N.parameterEvaluation hP χ₂ Z
      (((N.parameterFunctor χ₂ hP).obj Z).action (P.inclusion D) f₂) =
      N.parameterEvaluation hP χ₁ Z
        (((N.parameterFunctor χ₁ hP).obj Z).action (P.inclusion D) f₁))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (X : g) :
    N.parameterEvaluation hP χ₂ Z (((N.parameterFunctor χ₂ hP).obj Z).action X f₂) -
      N.parameterEvaluation hP χ₁ Z (((N.parameterFunctor χ₁ hP).obj Z).action X f₁) =
      ζ X • N.parameterEvaluation hP χ₁ Z f₁ := by
  have hX : X ∈ N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule := by
    rw [hspan]
    trivial
  obtain ⟨Y, hY, _, ⟨D, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hX
  have hYeq := N.parameterEvaluation_action_sub hP Z ⟨Y, hY⟩ f₁ f₂ he
  rw [hparabolic] at hYeq
  have hk : ζ (P.inclusion.toLinearMap D) = 0 := hζ D
  have hcompact' : N.parameterEvaluation hP χ₂ Z
      (((N.parameterFunctor χ₂ hP).obj Z).action (P.inclusion.toLinearMap D) f₂) =
      N.parameterEvaluation hP χ₁ Z
        (((N.parameterFunctor χ₁ hP).obj Z).action (P.inclusion.toLinearMap D) f₁) := hcompact D
  simp only [map_add, LinearMap.add_apply]
  rw [hk, add_zero, ← hYeq, hcompact']
  abel

/-- For two compact intertwiners from a common rational compact type,
equality of their evaluations on the whole type also identifies their
evaluated compact infinitesimal actions. -/
theorem parameterEvaluation_action_sub_of_matched_compact_maps
    {χ₁ χ₂ : PairCharacter N.parabolicData.parabolicPair}
    {U : Type u} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U]
    (j₁ : letI := ((N.parameterFunctor χ₁ hP).obj Z).coaction
      Hom ℂ A U ((N.parameterFunctor χ₁ hP).obj Z).V)
    (j₂ : letI := ((N.parameterFunctor χ₂ hP).obj Z).coaction
      Hom ℂ A U ((N.parameterFunctor χ₂ hP).obj Z).V)
    (he : ∀ u : U, N.parameterEvaluation hP χ₁ Z (j₁ u) =
      N.parameterEvaluation hP χ₂ Z (j₂ u))
    (ζ : Module.Dual ℂ g)
    (hparabolic : ∀ X : N.parabolicData.parabolic,
      χ₂.differential X - χ₁.differential X = ζ X.val)
    (hζ : ∀ D, ζ (P.inclusion D) = 0)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (X : g) (u : U) :
    N.parameterEvaluation hP χ₂ Z (((N.parameterFunctor χ₂ hP).obj Z).action X (j₂ u)) -
      N.parameterEvaluation hP χ₁ Z (((N.parameterFunctor χ₁ hP).obj Z).action X (j₁ u)) =
      ζ X • N.parameterEvaluation hP χ₁ Z (j₁ u) := by
  refine N.parameterEvaluation_action_sub_of_span hP Z (j₁ u) (j₂ u) (he u)
    ζ hparabolic hζ (fun D ↦ ?_) hspan X
  have heq (Y : Representations.{u} P)
      (j : letI := Y.coaction; Hom ℂ A U Y.V) :
      Y.action (P.inclusion D) (j u) = j (coactComponent (tangentFunctional A D) u) := by
    let _ := Y.coaction
    rw [Y.differential]
    exact RationalComodule.differential_natural D j u
  rw [heq _ j₂, heq _ j₁]
  exact (he _).symm

end ClassicalFPP.OrdinaryInduction.NormalizedData
