import ClassicalFPP.SectionFourTangentDualNumbers

/-! Recovering identity tangent derivations from dual-number algebra points. -/

noncomputable section
open Langlands.LinearAlgebraicGroups

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {B : Type*} [CommRing B] [Bialgebra ℂ B]
local instance : Algebra B ℂ := counitAlgebra ℂ B

def dualNumberIdentityDerivation (p : B →ₐ[ℂ] DualNumber ℂ)
    (hp : ∀ b, (p b).fst = Coalgebra.counit (R := ℂ) b) : Derivation ℂ B ℂ where
  toLinearMap := (TrivSqZeroExt.sndHom ℂ ℂ).comp p.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change (p (a * b)).snd = a • (p b).snd + b • (p a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hp, hp]
    change Coalgebra.counit (R := ℂ) a * (p b).snd +
        (p a).snd * Coalgebra.counit (R := ℂ) b =
      Coalgebra.counit (R := ℂ) a * (p b).snd +
        Coalgebra.counit (R := ℂ) b * (p a).snd
    ring

def dualNumberIdentityTangent (p : B →ₐ[ℂ] DualNumber ℂ)
    (hp : ∀ b, (p b).fst = Coalgebra.counit (R := ℂ) b) :
    AlgebraicGroupLieAlgebra ℂ B :=
  identityDerivationEquivLeftInvariant ℂ B (dualNumberIdentityDerivation p hp)

theorem tangentFunctional_dualNumberIdentityTangent (p : B →ₐ[ℂ] DualNumber ℂ)
    (hp : ∀ b, (p b).fst = Coalgebra.counit (R := ℂ) b) (b : B) :
    tangentFunctional B (dualNumberIdentityTangent p hp) b = (p b).snd := by
  change Coalgebra.counit (R := ℂ)
      (extendIdentityDerivation ℂ B (dualNumberIdentityDerivation p hp) b) = (p b).snd
  exact counit_extendIdentityDerivation ℂ B (dualNumberIdentityDerivation p hp) b

end ClassicalFPP.SectionFour
