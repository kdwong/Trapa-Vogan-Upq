import ClassicalFPP.InflatedKernel
import ClassicalFPP.RationalPoints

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

theorem inflatedSubmodule_point
    (p : g →ₗ⁅ℂ⁆ h) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor A).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)
    (X : Representations Q) (S : (inflate p hp ha X).StableSubmodule)
    (k : A →ₐ[ℂ] ℂ) (v : S.asGK.V) :
    atPoint k X.coaction (S.inclusion v) = S.inclusion (atPoint k S.asGK.coaction v) := by
  have he := congrArg (fun d : TauCeti.Comodule ℂ A X.V ↦ atPoint k d (S.inclusion v))
    (inflate_coaction p hp ha X)
  exact he.symm.trans (atPoint_natural k (c := S.asGK.coaction)
    (d := (inflate p hp ha X).coaction) S.inclusion S.inclusion_intertwines.2.symm v)

end ClassicalFPP.Representations
