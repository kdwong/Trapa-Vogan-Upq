import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.TwistEquations
import SharedGK.RationalRepresentations.StandardCoordinates
import ClassicalFPP.RationalPoints
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import ClassicalFPP.PolynomialCharacterTwist

/-! Character twists and their inverses for an algebraic pair. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g}

/-- An algebraic character of a pair, including its infinitesimal character. -/
structure PairCharacter (P : GKCoordinates B g) where
  value : GroupLike ℂ B
  differential : g →ₗ⁅ℂ⁆ ℂ
  adjoint : ∀ x, differential.toLinearMap.rTensor B (P.adjoint.coact x) =
    differential x ⊗ₜ[ℂ] (1 : B)
  tangent : ∀ D, differential (P.inclusion D) = tangentFunctional B D (value : B)

/-- The differential of every integral nonnegative power of a character. -/
theorem tangentFunctional_groupLike_pow (c : GroupLike ℂ B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (n : ℕ) :
    tangentFunctional B D ((c : B) ^ n) = (n : ℂ) * tangentFunctional B D (c : B) := by
  have hc := c.isGroupLikeElem_val.counit_eq_one
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    have h := tangentFunctional_mul (B := B) D 1 1
    have he : Coalgebra.counit (R := ℂ) (1 : B) = 1 := map_one (Bialgebra.counitAlgHom ℂ B)
    simp only [one_mul, he, mul_one] at h
    have e := congrArg (fun z : ℂ ↦ z - tangentFunctional B D 1) h
    simpa only [sub_self, add_sub_cancel_left] using e.symm
  | succ n ih =>
    rw [pow_succ, tangentFunctional_mul, ih, hc,
      ← Bialgebra.counitAlgHom_apply, map_pow]
    simp only [Bialgebra.counitAlgHom_apply, hc, one_pow, mul_one, one_mul, Nat.cast_succ]
    rw [add_mul, one_mul]

end ClassicalFPP
