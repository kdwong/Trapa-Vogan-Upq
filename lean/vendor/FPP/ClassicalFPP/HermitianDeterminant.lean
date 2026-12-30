import ClassicalFPP.AdjointTrace
import ClassicalFPP.CoordinateConjugation

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Two maps preserving a perfect sesquilinear pairing have conjugate reciprocal determinants. -/
theorem conj_det_mul_det_eq_one_of_pairing
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.SeparatingLeft)
    (A : V ≃ₗ[ℂ] V) (D : Module.End ℂ V)
    (h : ∀ x y, H (A x) (D y) = H x y) :
    conj A.toLinearMap.det * D.det = 1 := by
  have hadj (x y : V) : H (A.symm x) y = H x (D y) := by
    have he := h (A.symm x) y
    rw [A.apply_symm_apply] at he
    exact he.symm
  have hd := det_eq_conj_of_adjoint H hH A.symm.toLinearMap D hadj
  have hid : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext A.apply_symm_apply
  rw [hd, ← map_mul, ← LinearMap.det_comp, hid, LinearMap.det_id, map_one]

namespace RationalComodule

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

private def pointEquiv (c : TauCeti.Comodule ℂ B V) (p : WithConv (B →ₐ[ℂ] ℂ)) : V ≃ₗ[ℂ] V where
  toFun := atPoint p.ofConv c
  invFun := atPoint (p⁻¹).ofConv c
  left_inv x := by rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  right_inv x := by rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  map_add' := (atPoint p.ofConv c).map_add
  map_smul' := (atPoint p.ofConv c).map_smul

/-- A rational representation with a separating invariant sesquilinear form
has a determinant character unitary for its algebraic real form. -/
theorem det_atPoint_conjugate_mul (c : TauCeti.Comodule ℂ B V) (γ : CoordinateConjugation B)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.SeparatingLeft)
    (h : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x y,
      H (atPoint (γ.point p).ofConv c x) (atPoint p.ofConv c y) = H x y)
    (p : WithConv (B →ₐ[ℂ] ℂ)) :
    conj (atPoint (γ.point p).ofConv c).det * (atPoint p.ofConv c).det = 1 :=
  conj_det_mul_det_eq_one_of_pairing H hH (pointEquiv c (γ.point p)) (atPoint p.ofConv c) (h p)

end RationalComodule
end ClassicalFPP
