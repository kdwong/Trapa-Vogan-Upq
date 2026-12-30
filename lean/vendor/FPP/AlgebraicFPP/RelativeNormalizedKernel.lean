import ClassicalFPP.SectionFourRelativeNormalizedInduction

/-! Recognition of normalized coefficients from the kernel of the Levi projection. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.RelativeNormalizedInductionData
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

/-- A relative normalized coefficient has the determinant differential
on the kernel of the Levi projection. -/
def NormalizedKernel (V : Representations.{0} N.parabolicPair) : Prop :=
  ∀ x, N.projection x = 0 → ∀ v, V.action x v =
    LinearMap.trace ℂ N.radical.V (N.radical.action x) • v

theorem determinant_apply (x : N.parabolic) :
    N.determinant.differential x = LinearMap.trace ℂ N.radical.V (N.radical.action x) :=
  pairDeterminantCharacter_one_apply N.radical x

/-- Removing the determinant makes the action factor through the
Levi projection. -/
theorem untwist_projection (j : l →ₗ⁅ℂ⁆ N.parabolic)
    (hj : ∀ z, N.projection (j z) = z)
    (V : Representations.{0} N.parabolicPair) (hV : N.NormalizedKernel V)
    (x : N.parabolic) :
    let U := pairCharacterTwist (inversePairCharacter N.determinant) V
    U.action (j (N.projection x)) = U.action x := by
  let U := pairCharacterTwist (inversePairCharacter N.determinant) V
  have hz (w : N.parabolic) (hw : N.projection w = 0) : U.action w = 0 := by
    apply LinearMap.ext
    intro v
    let y : V.V := v
    change (pairCharacterTwist (inversePairCharacter N.determinant) V).action w y = (0 : V.V)
    rw [pairCharacterTwist_action,inversePairCharacter_differential,N.determinant_apply,
      hV w hw,neg_smul,add_neg_cancel]
  exact sub_eq_zero.mp ((map_sub U.action (j (N.projection x)) x).symm.trans
    (hz _ (by rw [map_sub,hj,sub_self])))

end SectionFour.RelativeNormalizedInductionData

end ClassicalFPP
