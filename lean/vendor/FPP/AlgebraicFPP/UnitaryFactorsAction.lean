import AlgebraicFPP.UnitaryFactorsDifferential
import AlgebraicFPP.TwoRowContraction
import ClassicalFPP.SectionFourOriginalRationalOccurrence

/-! Compact tensor factors and their two matrix Lie actions. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ContDiff Manifold Matrix.Norms.Operator
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 915000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour UnitarySection
namespace UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "V[" r "]" => Fin r → ℂ
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] {p q : ℕ}
  {C : UnitaryCompactCoordinates A p q} {τ : CompactType A}
local notation "B" => ℂ ⊗[ℝ] A
local notation "K" => AlgebraicGroupLieAlgebra ℂ (B)
open BilinearCoefficient
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation:max "Vᶜ" τ:arg => (Fin (τ).dim → ℂ)

/-- The tangent representation of a compact type. -/
abbrev typeLie (τ : CompactType A) : (K) →ₗ⁅ℂ⁆ Module.End ℂ (Vᶜ τ) :=
  letI := τ.action
  RationalComodule.lieAction («B» := (B)) (Vᶜ τ)

/-- The matrix Lie action in one of the two original coordinates. -/
abbrev rowLie {n : ℕ} (δ : CompactType A[n]) : (M[n]) →ₗ⁅ℂ⁆ Module.End ℂ (Vᶜ δ) :=
  originalCompactMatrixAction n δ.action

theorem rowLie_irreducible {n : ℕ} (δ : CompactType A[n+1]) :
    MatrixActionIrreducible (rowLie δ) :=
  matrixActionIrreducible_of_lie _
    (originalCompactType_matrixLieIrreducible_algebraic n
      (compactCoordinateAlgebraicPointsSeparate (n+1)) δ
      (compactOriginalCoordinate_connected (n+1)))

theorem rowLie_highest {n : ℕ} {δ : CompactType A[n+1]} {a : Fin (n+1) → ℤ}
    (h : RowHighest δ a) : MatrixActionHasHighestWeight (rowLie δ) a :=
  originalCompactType_matrixHighestWeight δ a h.native

theorem Factors.typeLie_apply (S : Factors C τ) (D : K) (z : (Vᶜ S.left) ⊗[ℂ] (Vᶜ S.right)) :
    typeLie τ D (S.equiv z) =
      S.equiv (tensorAction (rowLie S.left (topVelocity C D))
        (rowLie S.right (bottomVelocity C D)) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => exact S.differential D x y

end UnitaryPieri

end ClassicalFPP
