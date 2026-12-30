import AlgebraicFPP.Symplectic.ConjugatePairs
import AlgebraicFPP.Symplectic.SemilinearExact

/-! Images of stable subalgebras under conjugate-linear isomorphisms of pairs. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B g h : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}
  {γ : CoordinateConjugation B}

namespace PairAntiEquiv

variable (E : PairAntiEquiv P Q γ) (U V : LieSubalgebra ℂ g)

/-- The conjugate Lie subalgebra. -/
def image : LieSubalgebra ℂ h where
  toSubmodule := U.toSubmodule.comap E.lie.symm.toLinearMap
  lie_mem' {x y} hx hy := by
    change E.symm.lie ⁅x,y⁆ ∈ U
    rw [E.symm.bracket]
    exact U.lie_mem hx hy

theorem image_iff (x : g) : E.lie x ∈ E.image U ↔ x ∈ U := by
  change E.lie.symm (E.lie x) ∈ U ↔ _
  rw [E.lie.symm_apply_apply]

theorem image_mono (e : U ≤ V) : E.image U ≤ E.image V :=
  fun _ hx ↦ e hx

/-- Restriction of the conjugate-linear isomorphism to the subalgebra. -/
def sub (U : LieSubalgebra ℂ g) : U ≃ₛₗ[starRingEnd ℂ] E.image U where
  toFun x := ⟨E.lie x,(E.image_iff U x).mpr x.property⟩
  invFun y := ⟨E.lie.symm y,y.property⟩
  left_inv x := Subtype.ext (E.lie.symm_apply_apply x)
  right_inv y := Subtype.ext (E.lie.apply_symm_apply y)
  map_add' x y := Subtype.ext (E.lie.map_add (x : g) y)
  map_smul' a x := Subtype.ext (E.lie.map_smulₛₗ a (x : g))

theorem sub_val (x : U) : (E.sub U x : h) = E.lie x := rfl

theorem sub_bracket (x y : U) : E.sub U ⁅x,y⁆ = ⁅E.sub U x,E.sub U y⁆ :=
  Subtype.ext (E.bracket x y)

/-- Transport of a Lie homomorphism between two of the subalgebras. -/
def hom (f : U →ₗ⁅ℂ⁆ V) : E.image U →ₗ⁅ℂ⁆ E.image V where
  toLinearMap := Representations.Antilinear.hom (E.sub U) (E.sub V) f.toLinearMap
  map_lie' {x y} := by
    obtain ⟨x,rfl⟩ := (E.sub U).surjective x
    obtain ⟨y,rfl⟩ := (E.sub U).surjective y
    change Representations.Antilinear.hom (E.sub U) (E.sub V) f.toLinearMap ⁅E.sub U x,E.sub U y⁆ = _
    rw [← E.sub_bracket,Representations.Antilinear.eval]
    change E.sub V (f ⁅x,y⁆) = ⁅Representations.Antilinear.hom (E.sub U) (E.sub V) f.toLinearMap (E.sub U x),
      Representations.Antilinear.hom (E.sub U) (E.sub V) f.toLinearMap (E.sub U y)⁆
    rw [Representations.Antilinear.eval,Representations.Antilinear.eval,
      LieHom.map_lie,E.sub_bracket]
    <;> rfl

theorem hom_apply (f : U →ₗ⁅ℂ⁆ V) (x : U) :
    E.hom U V f (E.sub U x) = E.sub V (f x) :=
  Representations.Antilinear.eval _ _ _ _

end PairAntiEquiv
end ClassicalFPP
