import SharedGK.Modules.Basic
import ClassicalFPP.RationalPointSeparation

/-! Recognition of a group-like function by evaluation at the algebraic points. -/
noncomputable section
open Module WithConv ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace ClassicalFPP
set_option autoImplicit false

theorem groupLike_of_point_character {D : Type*} [CommRing D] [HopfAlgebra ℂ D]
    (hD : AlgebraicPointsSeparate D) (c : D)
    (h1 : (1 : WithConv (D →ₐ[ℂ] ℂ)).ofConv c = 1)
    (hm : ∀ k l : WithConv (D →ₐ[ℂ] ℂ), (k * l).ofConv c = k.ofConv c * l.ofConv c) :
    IsGroupLikeElem ℂ c := by
  refine ⟨?_, ?_⟩
  · simpa using h1
  · apply tensor_eq_of_algebraicPoints hD
    intro l
    apply hD
    intro k
    have he (t : D ⊗[ℂ] D) : k (LinearMap.tensorComponent l.toLinearMap t) =
        Algebra.TensorProduct.lift k l (fun _ _ ↦ Commute.all _ _) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t s ht hs => simp only [map_add, ht, hs]
      | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]
    rw [he, he]
    rw [← AlgHom.convMul_apply (toConv k) (toConv l) c]
    simpa using hm (toConv k) (toConv l)

end ClassicalFPP
