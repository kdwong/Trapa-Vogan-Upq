import ClassicalFPP.InflatedKernel

/-! Membership in the eigenspace of an operator on a restricted representation. -/

noncomputable section

open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g h : Type*} [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates A h} [Q.Presentation]

variable (p : g →ₗ⁅ℂ⁆ h) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor A).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)
    (X : Representations Q)

variable (f : Module.End ℂ X.V) (hf : restrictionIntertwines p hp ha X f)
    (T : Module.End ℂ X.V) (z : ℂ)

/-- A vector belongs to the restricted kernel if and only if it is a
$z$-eigenvector of $T$ or is zero. -/
abbrev IsRestrictedEigenspace : Prop :=
  ∀ v : X.V, v ∈ (inflatedKernel p hp ha X f hf).carrier ↔ T v = z • v

theorem isRestrictedEigenspace_of_sub (he : f = T - z • LinearMap.id) :
    IsRestrictedEigenspace p hp ha X f hf T z := by
  intro v
  rw [mem_inflatedKernel,he]
  change T v - z • v = 0 ↔ _
  exact sub_eq_zero

end ClassicalFPP.Representations
