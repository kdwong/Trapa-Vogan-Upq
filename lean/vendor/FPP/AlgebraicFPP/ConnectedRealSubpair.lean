import AlgebraicFPP.ConnectedSubpair
import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.PairCoordinateAdjointTransport

/-! Restriction of a real structure to a connected algebraic subpair. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionFour

variable {C F g k : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing F] [HopfAlgebra ℂ F]
  [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  {P : GKCoordinates C g} [R : P.Presentation] (Γ : PairConjugation P)
  {Q : GKCoordinates F k} [T : Q.Presentation]

/-- On a Lie subalgebra preserved by the original conjugation the
involution is the restriction of the original semilinear map. -/
def fixedRestriction (S : LieSubalgebra ℂ g) (h : ∀ x ∈ S, Γ.lie x ∈ S) :
    S ≃ₛₗ[starRingEnd ℂ] S where
  toFun x := ⟨Γ.lie x.val,h _ x.property⟩
  invFun x := ⟨Γ.lie x.val,h _ x.property⟩
  left_inv x := Subtype.ext (Γ.involutive x.val)
  right_inv x := Subtype.ext (Γ.involutive x.val)
  map_add' x y := Subtype.ext (map_add Γ.lie x.val y.val)
  map_smul' c x := Subtype.ext (Γ.lie.map_smulₛₗ c x.val)

variable [FiniteDimensional ℂ k]

/-- On a connected compact subgroup the infinitesimal inclusion
determines the restricted adjoint action, hence also the real structure. -/
theorem connected_real_subpair (r : C →ₐc[ℂ] F) (hp : AlgebraicPointsSeparate F)
    (hc : ∀ x : F, x*x = x → x = 0 ∨ x = 1)
    (j : k →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
    (hi : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap r D))
    (δ : CoordinateConjugation F) (hr : ∀ x, r (Γ.coordinate.equiv x) = δ.equiv (r x))
    (κ : k ≃ₛₗ[starRingEnd ℂ] k) (hκ : ∀ x, j (κ x) = Γ.lie (j x)) :
    ∃ γ : PairConjugation Q, γ.coordinate = δ ∧ γ.lie = κ := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ F) :=
    FiniteDimensional.of_injective Q.inclusion.toLinearMap T.injective
  have ha := pairCoordinate_adjoint_of_connected P Q r j hp hc
    R.adjoint_differential T.adjoint_differential hi
  exact ⟨pairCoordinateConjugation P Q r j hj Γ δ κ hκ hr hi ha,rfl,rfl⟩

end ClassicalFPP.CompactFactor
