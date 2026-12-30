import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalTwist
import SharedGK.Modules.Basic

/-! Equality of rational characters with the same differential on a connected group. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace RationalComodule

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A rational character of a connected point-separated group is
determined by its differential at the identity. -/
theorem groupLike_eq_of_differential
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hB : AlgebraicPointsSeparate B) (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    {η θ : GroupLike ℂ B}
    (h : ∀ D, tangentFunctional B D (η:B) = tangentFunctional B D (θ:B)) :
    η = θ := by
  letI : TauCeti.Comodule ℂ B ℂ := TauCeti.Comodule.trivial
  let c (χ : GroupLike ℂ B) := twist (V := ℂ) χ
  have hχ (χ : GroupLike ℂ B) (a : ℂ) : (c χ).coact a = a ⊗ₜ[ℂ] (χ:B) := by
    change shift ℂ (χ:B) (a ⊗ₜ[ℂ] (1:B)) = _
    rw [shift,LinearMap.lTensor_tmul]
    simp
  let f : ℂ →ₗ[ℂ] ℂ := LinearMap.id
  have ht : f.rTensor B ∘ₗ (c η).coact = (c θ).coact ∘ₗ f := by
    apply @colinear_of_lieIntertwining_of_connected B _ _ _ hB hc ℂ ℂ _ _ _ _ (c η) (c θ) f
    intro D a
    change LinearMap.tensorComponent (tangentFunctional B D) ((c η).coact a) =
      LinearMap.tensorComponent (tangentFunctional B D) ((c θ).coact a)
    rw [hχ,hχ,LinearMap.tensorComponent_tmul,LinearMap.tensorComponent_tmul,h]
  apply GroupLike.val_injective
  apply hB
  intro p
  have he := LinearMap.congr_fun ht 1
  change (LinearMap.id : ℂ →ₗ[ℂ] ℂ).rTensor B ((c η).coact 1) = (c θ).coact 1 at he
  rw [hχ,hχ,LinearMap.rTensor_tmul,LinearMap.id_apply] at he
  have hp := congrArg (LinearMap.tensorComponent p.toLinearMap) he
  simp only [LinearMap.tensorComponent_tmul,smul_eq_mul,mul_one] at hp
  exact hp

end RationalComodule

end ClassicalFPP
