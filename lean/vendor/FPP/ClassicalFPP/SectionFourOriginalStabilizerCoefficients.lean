import ClassicalFPP.LeftTensorComponents
import ClassicalFPP.SectionFourOriginalContentGrading
import ClassicalFPP.SectionFourCompactLeviPoints

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {V S T : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]

variable (n : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin n ⊕ Fin n
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR

/-- An entry of the original complexified defining Lie action. -/
def originalLieMatrixEntry (i j : Idx) : g →ₗ[ℂ] ℂ :=
  (LinearMap.proj j).comp ((LinearMap.proj i).comp
    ((LieAlgebra.Symplectic.sp (Fin n) ℂ).incl.toLinearMap.comp
      (symplecticComplexification (I := Fin n)).toLinearMap))

theorem originalLieMatrixEntry_apply (i j : Idx) (X : g) :
    originalLieMatrixEntry n i j X = (symplecticComplexification X).val i j := rfl

/-- Original defining entries separate scalar extensions of the original Lie algebra. -/
theorem originalLieMatrixEntry_tensor_ext {x y : g ⊗[ℂ] S}
    (h : ∀ i j, originalLeftComponent (originalLieMatrixEntry n i j) x =
      originalLeftComponent (originalLieMatrixEntry n i j) y) : x = y := by
  apply ClassicalFPP.CompactHecke.tensor_eq_of_components
  intro f
  apply (symplecticComplexification (I := Fin n)).injective
  apply Subtype.ext
  ext i j
  exact (originalLeftComponent_contraction (originalLieMatrixEntry n i j) f x).symm.trans
    ((congrArg f (h i j)).trans
      (originalLeftComponent_contraction (originalLieMatrixEntry n i j) f y))

private theorem compactDefiningPoint_inverse_transpose
    (p : WithConv (A →ₐ[ℂ] ℂ)) :
    (compactSymplecticDefiningPoints n p⁻¹).val.val =
      ((compactComplexDefiningMatrix n).map p.ofConv).transpose := by
  let a := compactSymplecticDefiningPoints n p
  let b := compactSymplecticDefiningPoints n p⁻¹
  have hba : b.val.val * a.val.val = 1 := by
    have hg : compactSymplecticDefiningPoints n p⁻¹ *
        compactSymplecticDefiningPoints n p = 1 := by
      rw [← map_mul (compactSymplecticDefiningPoints n), inv_mul_cancel p, map_one]
    exact congrArg (fun k : symplecticComplexCompact (I := Fin n) ↦ k.val.val) hg
  have hO : a.val.val.transpose * a.val.val = 1 :=
    (mem_symplecticComplexCompact_iff a.val).mp a.property
  have hOO : a.val.val * a.val.val.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp
      ((Matrix.mem_orthogonalGroup_iff' _ _).mpr hO)
  have he : b.val.val = a.val.val.transpose := by
    calc
      _ = b.val.val * (a.val.val * a.val.val.transpose) := by rw [hOO, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hba, Matrix.one_mul]
  exact he.trans (congrArg Matrix.transpose (compactSymplecticDefiningPoints_matrix n p))

/-- Universal coefficients of the actual original adjoint coaction. -/
theorem compactOriginalAdjoint_coefficient (X : g) (i j : Idx) :
    originalLeftComponent (originalLieMatrixEntry n i j)
        ((compactOriginalAdjoint n).coact X) =
      (compactComplexDefiningMatrix n *
        (symplecticComplexification X).val.map (algebraMap ℂ A) *
          (compactComplexDefiningMatrix n).transpose) i j := by
  apply compactCoordinateAlgebraicPointsSeparate n
  intro p
  have hl := originalLeftComponent_contraction (originalLieMatrixEntry n i j)
    p.toLinearMap ((compactOriginalAdjoint n).coact X)
  refine hl.trans ?_
  change (symplecticComplexification
    (atPoint p (compactOriginalAdjoint n) X)).val i j = _
  rw [compactOriginalAdjoint_atPoint n (toConv p),
    compactSymplecticDefiningPoints_matrix,
    compactDefiningPoint_inverse_transpose]
  have hm : ((symplecticComplexification X).val.map (algebraMap ℂ A)).map p =
      (symplecticComplexification X).val := by
    ext k l
    exact p.commutes _
  change ((compactComplexDefiningMatrix n).map p *
      (symplecticComplexification X).val *
        ((compactComplexDefiningMatrix n).map p).transpose) i j =
    ((compactComplexDefiningMatrix n *
      (symplecticComplexification X).val.map (algebraMap ℂ A) *
        (compactComplexDefiningMatrix n).transpose).map p) i j
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hm]

end ClassicalFPP.SectionFour
