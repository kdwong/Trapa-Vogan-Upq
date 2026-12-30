import AlgebraicFPP.UnitaryBlockQuotientExistence
import AlgebraicFPP.BlockQuotientKernel
import ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-! The compact split Cartan inside the compact Levi, with its defining ideal. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B) (s : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ)

theorem restricted_split_one :
    ((C.splitCompactMatrix s).map r).map (Bialgebra.counitAlgHom ℂ B) = 1 := by
  have he : (Bialgebra.counitAlgHom ℂ B).comp r.toAlgHom =
      (Bialgebra.counitAlgHom ℂ A₁) :=
    AlgHom.ext fun x ↦ CoalgHomClass.counit_comp_apply r x
  change (C.splitCompactMatrix s).map ((Bialgebra.counitAlgHom ℂ B).comp r.toAlgHom) = _
  rw [he,unitarySplitCompactMatrix_eval,C.compactMatrix_one,mul_one]
  exact Matrix.nonsing_inv_mul (s : M) ((Matrix.isUnit_iff_isUnit_det _).mp s.isUnit)

theorem restricted_split_mul (x y : WithConv (B →ₐ[ℂ] ℂ)) :
    ((C.splitCompactMatrix s).map r).map (x*y).ofConv =
      ((C.splitCompactMatrix s).map r).map x.ofConv *
        ((C.splitCompactMatrix s).map r).map y.ofConv := by
  let U := C.splitCompactMatrix s
  change U.map ((x*y).ofConv.comp r.toAlgHom) =
    U.map (x.ofConv.comp r.toAlgHom) * U.map (y.ofConv.comp r.toAlgHom)
  rw [AlgHom.convMul_comp_bialgHom_distrib x y r]
  unfold U
  rw [unitarySplitCompactMatrix_eval,unitarySplitCompactMatrix_eval,
    unitarySplitCompactMatrix_eval,C.compactMatrix_mul,
    ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul]

theorem exists_split_quotient (hr : Function.Surjective r)
    (hk : RingHom.ker r.toAlgHom.toRingHom = C.blockCompactIdeal d)
    (hB : AlgebraicPointsSeparate B) :
    ∃ (D : Type) (_ : CommRing D) (_ : HopfAlgebra ℂ D) (t : B →ₐc[ℂ] D),
      Function.Surjective t ∧ RingHom.ker (t.comp r).toAlgHom.toRingHom =
        C.splitCompactIdeal d s := by
  obtain ⟨D,hD,hDH,t,ht,hk'⟩ := exists_block_matrix_quotient hB
    ((C.splitCompactMatrix s).map r) (C.restricted_split_one r s)
    (C.restricted_split_mul r s) (fun i ↦ i)
  letI := hD
  letI := hDH
  refine ⟨D,hD,hDH,t,ht,?_⟩
  rw [diagonal_restriction_kernel r t hr (C.splitCompactMatrix s) hk',hk]
  rfl

end UnitaryMatrixCoordinates

end ClassicalFPP
