import ClassicalFPP.SectionFourSymplecticDefiningRepresentation

/-! A rational defining representation constructed from its actual
coordinate functions and their coalgebra identities. -/

noncomputable section
open Module TauCeti.Comodule
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {k B I : Type*} [CommRing k] [AddCommGroup B] [Module k B] [Coalgebra k B]
  [Fintype I] [DecidableEq I]

def definingMatrixCoact (T : Matrix I I B) : (I → k) →ₗ[k] (I → k) ⊗[k] B :=
  (Pi.basisFun k I).constr k (fun j ↦ ∑ i, (Pi.basisFun k I i) ⊗ₜ[k] T i j)

theorem definingMatrixCoact_basis (T : Matrix I I B) (j : I) :
    definingMatrixCoact T (Pi.basisFun k I j) =
      ∑ i, (Pi.basisFun k I i) ⊗ₜ[k] T i j := by
  simp [definingMatrixCoact]

/-- The coordinate matrix coalgebra identities construct the actual
defining comodule, rather than assuming a rational representation. -/
def definingMatrixComodule (T : Matrix I I B)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (T i j) = ∑ l, T i l ⊗ₜ[k] T l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (T i j) = if i = j then 1 else 0) :
    TauCeti.Comodule k B (I → k) where
  coact := definingMatrixCoact T
  coassoc := by
    apply (Pi.basisFun k I).ext
    intro j
    simp only [LinearMap.comp_apply, definingMatrixCoact_basis, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, hΔ]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    rfl
  lTensor_counit_comp_coact := by
    apply (Pi.basisFun k I).ext
    intro j
    simp only [LinearMap.comp_apply, definingMatrixCoact_basis, map_sum,
      LinearMap.lTensor_tmul, hε]
    simp [apply_ite]

/-- The coefficient matrix of the constructed representation is exactly
the original coordinate matrix. -/
theorem definingMatrixComodule_coefficients (T : Matrix I I B)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (T i j) = ∑ l, T i l ⊗ₜ[k] T l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (T i j) = if i = j then 1 else 0) :
    letI := definingMatrixComodule T hΔ hε
    coefficientMatrix (C := B) (Pi.basisFun k I) = T := by
  letI := definingMatrixComodule T hΔ hε
  ext i j
  rw [coefficientMatrix_apply, matrixCoefficient_def]
  change TensorProduct.lid k B
    (TensorProduct.map ((Pi.basisFun k I).coord i) LinearMap.id
      (definingMatrixCoact T (Pi.basisFun k I j))) = T i j
  rw [definingMatrixCoact_basis]
  simp [TensorProduct.map_tmul, Basis.coord_apply, Pi.basisFun_repr, Pi.single_apply]

end ClassicalFPP.SectionFour
