import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

noncomputable section

open Langlands.LinearAlgebraicGroups

namespace ClassicalFPP

variable {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

local instance tangentQuotientSourceCounitAlgebra : Algebra A ℂ := counitAlgebra ℂ A
local instance tangentQuotientTargetCounitAlgebra : Algebra B ℂ := counitAlgebra ℂ B

/-- A left invariant algebraic tangent vector is determined by its functional at the identity. -/
theorem tangentFunctional_injective : Function.Injective (tangentFunctional A) := by
  intro D E h
  apply (identityDerivationEquivLeftInvariant ℂ A).symm.injective
  apply Derivation.ext
  intro a
  exact LinearMap.congr_fun h a

/-- A tangent functional annihilating the kernel of a Hopf quotient descends to
an algebraic tangent vector of the subgroup. -/
theorem exists_tangentFunctional_descend
    (r : A →ₐc[ℂ] B) (hr : Function.Surjective r) (D : AlgebraicGroupLieAlgebra ℂ A)
    (h : LinearMap.ker r.toCoalgHom.toLinearMap ≤ LinearMap.ker (tangentFunctional A D)) :
    ∃ E : AlgebraicGroupLieAlgebra ℂ B,
      (tangentFunctional B E).comp r.toCoalgHom.toLinearMap = tangentFunctional A D := by
  let q := r.toCoalgHom.toLinearMap
  let e := LinearMap.quotKerEquivOfSurjective q hr
  let f := ((LinearMap.ker q).liftQ (tangentFunctional A D) h).comp e.symm.toLinearMap
  have hf (a : A) : f (r a) = tangentFunctional A D a := by
    change ((LinearMap.ker q).liftQ (tangentFunctional A D) h) (e.symm (q a)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  let d : Derivation ℂ B ℂ := Derivation.mk' f (by
    intro b c
    obtain ⟨x, rfl⟩ := hr b
    obtain ⟨y, rfl⟩ := hr c
    change f (r x * r y) = Coalgebra.counit (R := ℂ) (r x) * f (r y) +
      Coalgebra.counit (R := ℂ) (r y) * f (r x)
    rw [← map_mul, hf, hf, hf, CoalgHomClass.counit_comp_apply r,
      CoalgHomClass.counit_comp_apply r, tangentFunctional_mul]
    ring)
  let i := identityDerivationEquivLeftInvariant ℂ B
  refine ⟨i d, ?_⟩
  have hD := congrArg (fun v : Derivation ℂ B ℂ ↦ v.toLinearMap) (i.symm_apply_apply d)
  apply LinearMap.ext
  intro a
  exact (LinearMap.congr_fun hD (r a)).trans (hf a)

end ClassicalFPP

