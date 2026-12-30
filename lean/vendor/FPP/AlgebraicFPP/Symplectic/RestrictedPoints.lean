import AlgebraicFPP.Symplectic.InflatedKernelPoint

/-! Evaluation at a compact point on a submodule of a restricted Lie action. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g h : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates A h} [Q.Presentation]

variable (p : g →ₗ⁅ℂ⁆ h) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor A).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)
    (X : Representations Q) (f : Module.End ℂ X.V) (hf : restrictionIntertwines p hp ha X f)

/-- The inclusion of a restricted kernel intertwines the compact actions. -/
abbrev RestrictedKernelPoints : Prop :=
  ∀ (k : A →ₐ[ℂ] ℂ) (v : (inflatedKernel p hp ha X f hf).asGK.V),
    atPoint k X.coaction v.val =
      (atPoint k (inflatedKernel p hp ha X f hf).asGK.coaction v).val

theorem restrictedKernelPoints : RestrictedKernelPoints p hp ha X f hf :=
  inflatedSubmodule_point p hp ha X (inflatedKernel p hp ha X f hf)

end ClassicalFPP.Representations
