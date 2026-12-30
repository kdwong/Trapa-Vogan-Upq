import ClassicalFPP.InflatedEigenspace

/-! Kernels of endomorphisms after restriction along a morphism of pairs. -/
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

/-- Intertwining after restriction, expressed on the original vector space. -/
abbrev restrictionIntertwines (f : Module.End ℂ X.V) : Prop :=
  (inflate p hp ha X).Intertwines (inflate p hp ha X) f

/-- The stable kernel of a restricted endomorphism. -/
def inflatedKernel (f : Module.End ℂ X.V) (hf : restrictionIntertwines p hp ha X f) :
    (inflate p hp ha X).StableSubmodule :=
  stableKernel (X := inflate p hp ha X) (Y := inflate p hp ha X) (f := f) hf

theorem mem_inflatedKernel (f : Module.End ℂ X.V) (hf : restrictionIntertwines p hp ha X f)
    (v : X.V) :
    v ∈ (inflatedKernel p hp ha X f hf).carrier ↔ f v = 0 := Iff.rfl

/-- A compact endomorphism commuting with the restricted Lie action
intertwines the restricted representation after subtraction of any scalar. -/
theorem restriction_eigen (T : Module.End ℂ X.V) (hc : ∀ Z, ⁅T, X.action (p Z)⁆ = 0)
    (z : ℂ) :
    letI := X.coaction
    ∀ f : Hom ℂ A X.V X.V, f.toLinearMap = T - z • LinearMap.id →
    restrictionIntertwines p hp ha X f.toLinearMap :=
  inflate_eigen_intertwines p hp ha X T hc z

end ClassicalFPP.Representations
