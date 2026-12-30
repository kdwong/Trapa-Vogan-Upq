import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.CharacterData

noncomputable section
set_option backward.isDefEq.respectTransparency false
open HopfAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing
open RationalComodule
variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g}

private theorem tangentFunctional_groupLike_inverse (c : GroupLike ℂ B)
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    tangentFunctional B D (c⁻¹ : GroupLike ℂ B) = -tangentFunctional B D (c : B) := by
  have hzero : tangentFunctional B D 1 = 0 := by
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using tangentFunctional_groupLike_pow c D 0
  have h := tangentFunctional_mul (B := B) D (c : B) (c⁻¹ : GroupLike ℂ B)
  rw [show (c : B) * (c⁻¹ : GroupLike ℂ B) = 1 from c.isGroupLikeElem_val.mul_antipode_cancel,
    hzero, c.isGroupLikeElem_val.counit_eq_one,
    (c⁻¹).isGroupLikeElem_val.counit_eq_one, one_mul, mul_one] at h
  have e := congrArg (fun z : ℂ ↦ z - tangentFunctional B D (c : B)) h
  have he : -tangentFunctional B D (c : B) =
      tangentFunctional B D (c⁻¹ : GroupLike ℂ B) := by
    simpa only [zero_sub, add_sub_cancel_left] using e
  exact he.symm

/-- The inverse algebraic pair character has the negative differential. -/
def inversePairCharacter (χ : PairCharacter P) : PairCharacter P where
  value := χ.value⁻¹
  differential :=
    { toLinearMap := -χ.differential.toLinearMap
      map_lie' := by
        intro x y
        change -χ.differential ⁅x, y⁆ = ⁅-χ.differential x, -χ.differential y⁆
        rw [χ.differential.map_lie]
        simp only [Ring.lie_def, mul_comm, sub_self, neg_zero] }
  adjoint := by
    intro x
    change (-χ.differential.toLinearMap).rTensor B (P.adjoint.coact x) =
      (-χ.differential x) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_neg, LinearMap.neg_apply, χ.adjoint, TensorProduct.neg_tmul]
  tangent := by
    intro D
    change -χ.differential (P.inclusion D) = tangentFunctional B D (χ.value⁻¹ : GroupLike ℂ B)
    rw [χ.tangent, tangentFunctional_groupLike_inverse]

theorem inversePairCharacter_differential (χ : PairCharacter P) (x : g) :
    (inversePairCharacter χ).differential x = -χ.differential x := rfl

end ClassicalFPP
