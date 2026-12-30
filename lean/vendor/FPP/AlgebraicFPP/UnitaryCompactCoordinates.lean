import AlgebraicFPP.UnitaryAngularWeight
import ClassicalFPP.SectionSixBorelCharacterTangent

/-! The rational defining matrix on the compact Levi and its angular eigenspaces. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open private ClassicalFPP.SectionSix.unitaryCompactMatrix_tangent
  from ClassicalFPP.SectionSixBorelCharacterTangent
open private ClassicalFPP.SectionSix.unitaryCompactBlockMatrix_mul
  from ClassicalFPP.SectionSixBorelCompactCharacter

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

/-- The defining representation restricted to the compact block Levi. -/
def definingMatrix : Matrix (I) (I) B := C.compactCoordinateMatrix.map Q.restriction

theorem defining_eval (k : B →ₐ[ℂ] ℂ) :
    Q.definingMatrix.map k = C.compactCoordinateMatrix.map
      (k.comp Q.restriction.toAlgHom) := rfl

theorem defining_one : Q.definingMatrix.map (Bialgebra.counitAlgHom ℂ B) = 1 := by
  have h : (Bialgebra.counitAlgHom ℂ B).comp Q.restriction.toAlgHom =
      (1 : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)).ofConv := by
    apply AlgHom.ext
    exact fun _ ↦ CoalgHomClass.counit_comp_apply Q.restriction _
  rw [Q.defining_eval,h,unitaryCompactCoordinateMatrix_eval]
  simp [unitaryBlockDiagonal]

theorem defining_mul (x y : WithConv (B →ₐ[ℂ] ℂ)) :
    Q.definingMatrix.map (x*y).ofConv =
      Q.definingMatrix.map x.ofConv * Q.definingMatrix.map y.ofConv := by
  rw [Q.defining_eval,Q.defining_eval,Q.defining_eval,
    AlgHom.convMul_comp_bialgHom_distrib x y Q.restriction]
  simp only [unitaryCompactCoordinateMatrix_eval,toConv_ofConv,map_mul,
    Prod.fst_mul,Prod.snd_mul,Units.val_mul]
  exact (ClassicalFPP.SectionSix.unitaryCompactBlockMatrix_mul _ _ _ _).symm

theorem defining_tangent (Z : AlgebraicGroupLieAlgebra ℂ B) :
    Q.definingMatrix.map (tangentFunctional B Z) =
      C.lie (Q.leviPair.inclusion Z).val := by
  obtain ⟨j,hj,hi⟩ := Q.ambient_restriction.1
  have he : (Q.leviPair.inclusion Z).val = P.inclusion (j Z) :=
    (DFunLike.congr_fun Q.levi_inclusion.1 Z).trans (DFunLike.congr_fun hi Z).symm
  rw [he,← ClassicalFPP.SectionSix.unitaryCompactMatrix_tangent (C := C),hj]
  rfl

theorem defining_support (i j : I)
    (h : d.angularWeight (finSumFinEquiv.symm i) ≠ d.angularWeight (finSumFinEquiv.symm j)) :
    Q.definingMatrix i j = 0 := by
  by_cases he : d.coordinateBlock i = d.coordinateBlock j
  · unfold UnitaryBlockDatum.coordinateBlock at he
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp only [hi,hj,UnitaryBlockDatum.angularWeight,Sum.elim_inl,Sum.elim_inr] at he h
    · exact (h (by rw [he])).elim
    · simp [definingMatrix,compactCoordinateMatrix,hi,hj]
    · simp [definingMatrix,compactCoordinateMatrix,hi,hj]
    · exact (h (by rw [he])).elim
  change C.compactCoordinateMatrix i j ∈ RingHom.ker Q.restriction.toAlgHom.toRingHom
  rw [Q.restriction_kernel]
  exact Ideal.subset_span ⟨i,j,he,rfl⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
