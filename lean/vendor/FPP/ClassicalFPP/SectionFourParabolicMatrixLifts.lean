import ClassicalFPP.SectionFourParabolicMatrixSection
import ClassicalFPP.SectionFourMatrixRootOperators
import ClassicalFPP.ParabolicLeviDerivedCharacter

/-! Actual matrix coroots and the scalar central direction inside a product Levi. -/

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
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "f" => e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin n) (Fin n) ℂ) S)
local notation "pr" => (LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom
local notation "I" => productMatrixCartanInclusion Q n e r hr

include hr

private theorem matrixCoroot_section_mem_derived (i j : Fin n) (hij : i ≠ j) :
    (f) (matrixCoroot n i j).val ∈ Q.leviDerived := by
  have he : (f) (matrixCoroot n i j).val =
      ⁅(f) (Matrix.single i j 1), (f) (Matrix.single j i 1)⁆ := by
    rw [← LieHom.map_lie, matrixCoroot_coe]
    exact congrArg (f) (TauCeti.isSl2Triple_matrix_single i j hij).lie_e_f.symm
  rw [he]
  change ⁅_, _⁆ ∈ derivedSeriesOfIdeal ℂ Q.l (0 + 1) ⊤
  rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

/-- Every actual matrix coroot is an element of the semisimple derived Levi Cartan. -/
def productMatrixDerivedCoroot (i j : Fin n) (hij : i ≠ j) : Q.leviDerivedCartan :=
  ⟨⟨(f) (matrixCoroot n i j).val, matrixCoroot_section_mem_derived Q n e r hr i j hij⟩,
    (I) (matrixCoroot n i j) |>.property⟩

/-- Its inclusion is the original full-Cartan section of that matrix coroot. -/
theorem productMatrixDerivedCoroot_inclusion (i j : Fin n) (hij : i ≠ j) :
    Q.leviDerivedCartanInclusion (productMatrixDerivedCoroot Q n e r hr i j hij) =
      (I) (matrixCoroot n i j) := rfl

/-- The original Cartan projection of the derived lift is exactly the matrix coroot. -/
theorem productMatrixDerivedCoroot_projection (i j : Fin n) (hij : i ≠ j) :
    r (Q.leviDerivedCartanInclusion (productMatrixDerivedCoroot Q n e r hr i j hij)) =
      matrixCoroot n i j :=
  DFunLike.congr_fun (productMatrixCartanInclusion_projection Q n e r hr) (matrixCoroot n i j)

private theorem matrixScalar_section_mem_center : (f) (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Q.leviCenter := by
  apply (mem_maxTrivSubmodule ℂ Q.l Q.l _).mpr
  intro x
  apply e.symm.injective
  change e.symm ⁅x, e (1, 0)⁆ = e.symm 0
  rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, map_zero]
  change (⁅(e.symm x).1, (1 : Matrix (Fin n) (Fin n) ℂ)⁆, ⁅(e.symm x).2, (0 : S)⁆) = (0, 0)
  rw [lie_zero]
  apply Prod.ext
  · change (e.symm x).1 * 1 - 1 * (e.symm x).1 = 0
    rw [mul_one, one_mul, sub_self]
  · rfl

/-- The actual scalar matrix defines the full general linear central direction in the original Levi. -/
def productMatrixScalarCenter : Q.leviCenter :=
  ⟨(f) (1 : Matrix (Fin n) (Fin n) ℂ), matrixScalar_section_mem_center Q n e r hr⟩

/-- Its original Cartan coordinate is the constructed diagonal identity section. -/
theorem productMatrixScalarCenter_inclusion :
    Q.leviCenterCartanInclusion (productMatrixScalarCenter Q n e r hr) =
      (I) (matrixDiagonalParameter n (fun _ ↦ 1)) := by
  apply Subtype.ext
  change (((f) (1 : Matrix (Fin n) (Fin n) ℂ) : Q.l) : ℂ ⊗[ℝ] g₀) =
    (((f) (Matrix.diagonal (fun _ : Fin n ↦ (1 : ℂ))) : Q.l) : ℂ ⊗[ℝ] g₀)
  rw [Matrix.diagonal_one]

/-- The full central identity matrix is retained by the actual Cartan projection. -/
theorem productMatrixScalarCenter_projection :
    (r (Q.leviCenterCartanInclusion (productMatrixScalarCenter Q n e r hr))).val =
      (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [productMatrixScalarCenter_inclusion]
  have he := DFunLike.congr_fun (productMatrixCartanInclusion_projection Q n e r hr)
    (matrixDiagonalParameter n (fun _ ↦ 1))
  exact (congrArg Subtype.val he).trans Matrix.diagonal_one

end ClassicalFPP.SectionFour
