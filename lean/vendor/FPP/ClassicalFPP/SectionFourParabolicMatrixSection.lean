import ClassicalFPP.SectionFourParabolicProductCartanProjection
import ClassicalFPP.SectionFourMatrixHeightOrder

/-! The actual diagonal Cartan and positive matrix section of a product Levi. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {S : Type*} [LieRing S] [LieAlgebra ℂ S] (n : ℕ)
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)

local notation "G" => ℂ ⊗[ℝ] g₀
local notation "h" => Q.C.h
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin n) (Fin n) ℂ) S)
local notation "pr" => (LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom

variable (hr : (matrixDiagonalLie n).incl.comp r =
  ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
    (LieSubalgebra.inclusion Q.cartan_le_levi))

include hr

private theorem matrixSection_lie (H : h) (A : Matrix (Fin n) (Fin n) ℂ) :
    ⁅(j) H, (f) A⁆ = (f) ⁅(r H : Matrix (Fin n) (Fin n) ℂ), A⁆ := by
  apply e.symm.injective
  change e.symm ⁅(j) H, e (A, 0)⁆ = e.symm (e (⁅(r H : Matrix (Fin n) (Fin n) ℂ), A⁆, 0))
  rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
  have he : (e.symm ((j) H)).1 = (r H).val := (DFunLike.congr_fun hr H).symm
  change (⁅(e.symm ((j) H)).1, A⁆, ⁅(e.symm ((j) H)).2, (0 : S)⁆) = (⁅(r H : Matrix (Fin n) (Fin n) ℂ), A⁆, 0)
  rw [he, lie_zero]

private theorem matrixDiagonalSection_mem_cartan (A : matrixDiagonalLie n) :
    (((f) A.val : Q.l) : G) ∈ (h) := by
  have hz (H : h) : ⁅H.val, (((f) A.val : Q.l) : G)⁆ = 0 := by
    have he := matrixSection_lie Q n e r hr H A.val
    rw [matrix_lie_eq_zero_of_isDiag (r H).property A.property, map_zero] at he
    exact congrArg Subtype.val he
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := h)]
  apply ((h).mem_normalizer_iff' _).mpr
  intro H hH
  rw [hz ⟨H, hH⟩]
  exact (h).zero_mem

/-- The full diagonal factor section lies in the actual original Cartan. -/
def productMatrixCartanInclusion : matrixDiagonalLie n →ₗ⁅ℂ⁆ (h) where
  toFun A := ⟨(((f) A.val : Q.l) : G), matrixDiagonalSection_mem_cartan Q n e r hr A⟩
  map_add' A B := Subtype.ext (congrArg (fun x : Q.l ↦ x.val) ((f).map_add A.val B.val))
  map_smul' z A := Subtype.ext (congrArg (fun x : Q.l ↦ x.val) ((f).map_smul z A.val))
  map_lie' {A B} := Subtype.ext (congrArg (fun x : Q.l ↦ x.val) ((f).map_lie A.val B.val))

/-- The constructed Cartan section is the actual product matrix inclusion. -/
theorem productMatrixCartanInclusion_square :
    (j).comp (productMatrixCartanInclusion Q n e r hr) =
      (f).comp (matrixDiagonalLie n).incl := by
  apply LieHom.ext
  intro A
  exact Subtype.ext rfl

/-- Restriction followed by the actual diagonal section is the identity. -/
theorem productMatrixCartanInclusion_projection :
    r.comp (productMatrixCartanInclusion Q n e r hr) = LieHom.id := by
  apply LieHom.ext
  intro A
  apply Subtype.ext
  have he := DFunLike.congr_fun hr (productMatrixCartanInclusion Q n e r hr A)
  change (r (productMatrixCartanInclusion Q n e r hr A)).val =
    (e.symm ((j) (productMatrixCartanInclusion Q n e r hr A))).1 at he
  change (r (productMatrixCartanInclusion Q n e r hr A)).val = A.val
  rw [he]
  change (e.symm (e (A.val, 0))).1 = A.val
  rw [LieEquiv.symm_apply_apply]

/-- Strictly lower matrix units in increasing real height order are
actual positive root vectors in the original Levi. -/
theorem productMatrix_lowerSection_positive (v : Fin n → ℝ) (hv : StrictMono v)
    (hH : (r Q.C.positiveElement).val = Matrix.diagonal (fun i ↦ (v i : ℂ)))
    (x : matrixLowerStrictLie n) : (f) x.val ∈ Q.leviPositiveRootSubalgebra := by
  let R := Q.leviPositiveRootSubalgebra.toSubmodule.comap
    ((f).toLinearMap.comp (matrixLowerStrictLie n).incl.toLinearMap)
  have hb (b : MatrixLowerIndex n) : matrixLowerBasis n b ∈ R := by
    let α : Module.Dual ℂ (h) := (matrixLowerWeight n b).comp r.toLinearMap
    have hα : 0 < (α Q.C.positiveElement).re := by
      change 0 < ((r Q.C.positiveElement).val b.val.1 b.val.1 -
        (r Q.C.positiveElement).val b.val.2 b.val.2).re
      rw [hH]
      simp only [Matrix.diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re]
      exact sub_pos.mpr (hv b.property)
    have hx : (((f) (matrixLowerBasis n b).val : Q.l) : G) ∈ rootSpace (h) α := by
      apply weightSpace_le_genWeightSpace
      rw [mem_weightSpace]
      intro H
      have he := matrixSection_lie Q n e r hr H (matrixLowerBasis n b).val
      rw [matrixLowerBasis_weight, map_smul] at he
      exact congrArg Subtype.val he
    exact LieSubmodule.mem_iSup_of_mem α (LieSubmodule.mem_iSup_of_mem hα hx)
  have hs : Submodule.span ℂ (Set.range (matrixLowerBasis n)) ≤ R :=
    Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hb b)
  rw [(matrixLowerBasis n).span_eq] at hs
  exact hs (Submodule.mem_top)

end ClassicalFPP.SectionFour
