import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryBlockQuotientExistence
import AlgebraicFPP.UnitaryBlockRestrictions
import AlgebraicFPP.UnitaryStandardSplitBasis
import AlgebraicFPP.UnitaryBlockHeight
import AlgebraicFPP.ClosedCompactRestriction

/-! The restricted compact action fixes the block grading. -/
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
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open ABPTV BlockInductionCoordinates
namespace BlockRestrictions
variable {s : d.StandardSplitBasis} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (W : C.BlockRestrictions d s.matrix B D)

local notation "O" => compactPullback P W.restriction

def blockElement (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q) : g :=
  C.lie.symm (heightMatrix d)

theorem blockElement_entries :
    C.lie (blockElement C d) = heightMatrix d :=
  C.lie.apply_symm_apply _

theorem diagonal_conjugation {I : Type} [DecidableEq I] [Fintype I]
    {u v : Matrix I I ℂ} (h : u * v = 1) (a : I → ℂ)
    (hz : ∀ i j, a i ≠ a j → u i j = 0) :
    u * diagonal a * v = diagonal a := by
  have hc : u * diagonal a = diagonal a * u := by
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases he : a i = a j
    · rw [he,mul_comm]
    · rw [hz i j he,zero_mul,mul_zero]
  rw [hc,Matrix.mul_assoc,h,mul_one]

theorem adjoint_matrix (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (x : g) :
    C.lie (atPoint k.ofConv P.adjoint x) =
      C.compactCoordinateMatrix.map k.ofConv * C.lie x *
        C.compactCoordinateMatrix.map (k⁻¹).ofConv := by
  rw [C.adjoint,unitaryCompactCoordinateMatrix_eval,unitaryCompactCoordinateMatrix_eval]
  simp only [toConv_ofConv,C.compact.points.map_inv k,Prod.fst_inv,Prod.snd_inv,
    ← Matrix.GeneralLinearGroup.coe_inv]

theorem block_fixed :
    (O).adjoint.coact (blockElement C d) = blockElement C d ⊗ₜ[ℂ] (1 : B) := by
  apply tensor_eq_of_algebraicPoints W.block_points
  intro f
  rw [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  change atPoint (toConv f).ofConv (O).adjoint _ = _
  rw [compactPullback_point]
  apply C.lie.injective
  change C.lie (atPoint (pointPullback W.restriction (toConv f)).ofConv P.adjoint
    (blockElement C d)) = C.lie (blockElement C d)
  rw [adjoint_matrix (C := C),blockElement_entries,heightMatrix]
  apply diagonal_conjugation
  · let k := pointPullback W.restriction (toConv f)
    exact (C.compactMatrix_mul k k⁻¹).symm.trans
      ((congrArg (fun y : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) ↦
        C.compactCoordinateMatrix.map y.ofConv) (mul_inv_cancel k)).trans C.compactMatrix_one)
  intro i j h
  have hn : d.coordinateBlock i ≠ d.coordinateBlock j := by
    intro e
    apply h
    unfold blockHeight
    rw [e]
  have hz : W.restriction (C.compactCoordinateMatrix i j) = 0 := by
    change C.compactCoordinateMatrix i j ∈ RingHom.ker W.restriction.toAlgHom.toRingHom
    rw [W.restriction_kernel]
    exact Ideal.subset_span ⟨i,j,hn,rfl⟩
  change f (W.restriction (C.compactCoordinateMatrix i j)) = 0
  rw [hz,map_zero]

end BlockRestrictions

end UnitaryMatrixCoordinates

end ClassicalFPP
