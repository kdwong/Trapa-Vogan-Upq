import ClassicalFPP.ParabolicInflation
import ClassicalFPP.PairSubquotients

/-! Endomorphisms of a restricted algebraic representation. -/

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

/-- If a compact intertwining operator commutes with the image of a Lie
homomorphism, its difference from a scalar intertwines the restricted action. -/
theorem inflate_eigen_intertwines
    (p : g →ₗ⁅ℂ⁆ h) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor A).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)
    (X : Representations Q) (T : Module.End ℂ X.V)
    (hc : ∀ Y, ⁅T, X.action (p Y)⁆ = 0)
    (z : ℂ) :
    letI := X.coaction
    ∀ f : Hom ℂ A X.V X.V, f.toLinearMap = T - z • LinearMap.id →
    (inflate p hp ha X).Intertwines (inflate p hp ha X) f.toLinearMap := by
  letI := X.coaction
  intro f hf
  constructor
  · intro Y v₁
    let v : X.V := v₁
    change f.toLinearMap (X.action (p Y) v) = X.action (p Y) (f.toLinearMap v)
    rw [hf]
    change T (X.action (p Y) v) - z • X.action (p Y) v =
      X.action (p Y) (T v - z • v)
    have h := LinearMap.congr_fun (hc Y) v
    change T (X.action (p Y) v) - X.action (p Y) (T v) = 0 at h
    rw [map_sub, map_smul, sub_eq_zero.mp h]
  · rw [inflate_coact]
    exact f.map_coact.symm

end ClassicalFPP.Representations
