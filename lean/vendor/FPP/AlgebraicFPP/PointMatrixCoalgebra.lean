import ClassicalFPP.SectionFourDefiningComodule
import ClassicalFPP.GroupLikePointCharacter

/-! Recognition of a rational matrix representation by multiplication at complex points. -/
noncomputable section
open CategoryTheory TauCeti TauCeti.Comodule Matrix WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace RationalComodule
variable {B I : Type} [CommRing B] [HopfAlgebra ℂ B] [Fintype I] [DecidableEq I]

/-- The coalgebra equations for a matrix of regular functions
are equivalent to the representation equations at separating points. -/
theorem comodule_of_point_matrix (hB : AlgebraicPointsSeparate B) (U : Matrix I I B)
    (hu : U.map (Bialgebra.counitAlgHom ℂ B) = 1)
    (hm : ∀ x y : WithConv (B →ₐ[ℂ] ℂ),
      U.map (x*y).ofConv = U.map x.ofConv * U.map y.ofConv) :
    ∃ c : TauCeti.Comodule ℂ B (I → ℂ), letI := c
      coefficientMatrix (C := B) (Pi.basisFun ℂ I) = U := by
  have hε (i j) : Coalgebra.counit (R := ℂ) (U i j) = if i = j then 1 else 0 :=
    (congrArg (fun T : Matrix I I ℂ ↦ T i j) hu).trans Matrix.one_apply
  have hΔ (i j) : Coalgebra.comul (R := ℂ) (U i j) = ∑ k, U i k ⊗ₜ[ℂ] U k j := by
    apply tensor_eq_of_algebraicPoints hB
    intro y
    apply hB
    intro x
    have he (t : B ⊗[ℂ] B) : x (LinearMap.tensorComponent y.toLinearMap t) =
        Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t s ht hs => simp only [map_add,ht,hs]
      | tmul a b => simp [LinearMap.tensorComponent_tmul,mul_comm]
    rw [he,he,← AlgHom.convMul_apply (toConv x) (toConv y) (U i j)]
    have h := congrArg (fun T : Matrix I I ℂ ↦ T i j) (hm (toConv x) (toConv y))
    simpa [Matrix.mul_apply] using h
  exact ⟨SectionFour.definingMatrixComodule U hΔ hε,
    SectionFour.definingMatrixComodule_coefficients U hΔ hε⟩

end RationalComodule

end ClassicalFPP
