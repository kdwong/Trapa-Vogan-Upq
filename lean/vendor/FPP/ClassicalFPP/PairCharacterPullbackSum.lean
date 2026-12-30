import ClassicalFPP.SectionFourPairDeterminantCharacter

/-! Pullback and finite sums of characters trivial on the compact group. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.PairCharacter

attribute [local instance] LieRing.ofAssociativeRing

variable {B g h : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}

/-- Pullback of a pair character along a rational Lie homomorphism
preserving the prescribed compact tangent inclusion. -/
def pullbackAlong (χ : PairCharacter Q) (p : g →ₗ⁅ℂ⁆ h)
    (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor B).comp P.adjoint.coact =
      Q.adjoint.coact.comp p.toLinearMap) : PairCharacter P where
  value := χ.value
  differential := χ.differential.comp p
  adjoint := by
    intro x
    have he := LinearMap.congr_fun ha x
    change p.toLinearMap.rTensor B (P.adjoint.coact x) = Q.adjoint.coact (p x) at he
    change (χ.differential.toLinearMap.comp p.toLinearMap).rTensor B (P.adjoint.coact x) =
      χ.differential (p x) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_comp_apply, he, χ.adjoint]
  tangent := by
    intro D
    change χ.differential (p (P.inclusion D)) = tangentFunctional B D (χ.value : B)
    have hi : p (P.inclusion D) = Q.inclusion D := DFunLike.congr_fun hp D
    exact (congrArg χ.differential hi).trans (χ.tangent D)

/-- Finite sums of invariant differentials with trivial compact character
give the simultaneous continuous inducing character. -/
def finiteTrivialSum {J : Type*} [Fintype J] (χ : J → PairCharacter P)
    (hχ : ∀ j, ((χ j).value : B) = 1) : PairCharacter P := by
  let D : g →ₗ[ℂ] ℂ := ∑ j, (χ j).differential.toLinearMap
  refine { value := 1, differential := ⟨D, ?_⟩, adjoint := ?_, tangent := ?_ }
  · intro x y
    change D ⁅x, y⁆ = ⁅D x, D y⁆
    simp only [D, LinearMap.sum_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
      Ring.lie_def, mul_comm, sub_self, Finset.sum_const_zero]
  · intro x
    change D.rTensor B (P.adjoint.coact x) = D x ⊗ₜ[ℂ] (1 : B)
    change (LinearMap.rTensorHom B (∑ j, (χ j).differential.toLinearMap))
      (P.adjoint.coact x) = D x ⊗ₜ[ℂ] (1 : B)
    simp only [map_sum, D, LinearMap.sum_apply, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun j _ ↦ (χ j).adjoint x
  · intro E
    have he : tangentFunctional B E 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (E.val 1) = 0
      rw [E.val.map_one_eq_zero, map_zero]
    change D (P.inclusion E) = tangentFunctional B E 1
    rw [he]
    simp only [D, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ((χ j).tangent E).trans ((congrArg (tangentFunctional B E) (hχ j)).trans he)

end ClassicalFPP.PairCharacter
