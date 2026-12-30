import ClassicalFPP.SectionTenPairSubalgebras

/-! Restrictions of isomorphisms of pairs to two subalgebras. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule RationalCoinduction

variable {A B g h l m : Type} [CommRing A] [CommRing B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]

variable [HopfAlgebra ℂ A] [HopfAlgebra ℂ B]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {P₀ : GKCoordinates A l} [P₀.Presentation] {Q₀ : GKCoordinates B m} [Q₀.Presentation]
  {j : h ≃ₗ⁅ℂ⁆ g} {j₀ : m ≃ₗ⁅ℂ⁆ l} {a : A ≃ₐc[ℂ] B}

theorem Identifies.subalgebras (u : Identifies P Q a j)
    {f : l →ₗ⁅ℂ⁆ g} {k : m →ₗ⁅ℂ⁆ h}
    (i : OverIdentity P₀ P f) (i' : OverIdentity Q₀ Q k)
    (hf : Function.Injective f) (he : ∀ x, j (k x) = f (j₀ x)) :
    Identifies P₀ Q₀ a j₀ where
  tangent t := by
    apply hf
    rw [← he,i'.tangent,u.tangent,i.tangent]
  adjoint p x := by
    apply hf
    rw [← he,i'.adjoint,u.adjoint,he,i.adjoint]

end ClassicalFPP.SectionTen
