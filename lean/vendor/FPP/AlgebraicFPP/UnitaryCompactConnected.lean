import AlgebraicFPP.CompactProductConnected
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.UnitaryMatrixCoordinates

/-! Connectedness in any rational compact coordinates for the unitary group. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open SectionFour TauCeti.GeneralLinear
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] {p q : ℕ}

open private tensor_points from AlgebraicFPP.CompactProductConnected

private theorem gl_connected (n : ℕ) (x : coordinateHopfAlgebra ℂ n) (hx : x*x = x) :
    x = 0 ∨ x = 1 := by
  letI := generalLinearCoordinate_isDomain n
  have hz : x * (x - 1) = 0 := by rw [mul_sub,hx,mul_one,sub_self]
  exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp

theorem unitary_connected (C : UnitaryCompactCoordinates A p q)
    (h : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (x : ℂ ⊗[ℝ] A) (hx : x*x = x) :
    x = 0 ∨ x = 1 := by
  let E := C.coordinate.symm
  let ε := Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A)
  have he (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) : k x = ε x := by
    have ht := tensor_points (gl_connected p) (gl_connected q)
      (E.symm x) (by rw [← map_mul,hx]) (k.comp E.toAlgHom) (ε.comp E.toAlgHom)
    simpa only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply] using ht
  have hs : ε x * (ε x - 1) = 0 := by rw [mul_sub,mul_one,← map_mul,hx,sub_self]
  rcases mul_eq_zero.mp hs with h0|h1
  · exact .inl (h _ _ fun k ↦ (he k).trans (h0.trans (map_zero k).symm))
  exact .inr (h _ _ fun k ↦ (he k).trans ((sub_eq_zero.mp h1).trans (map_one k).symm))

end ClassicalFPP.CompactFactor
