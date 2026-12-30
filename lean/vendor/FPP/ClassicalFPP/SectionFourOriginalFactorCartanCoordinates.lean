import ClassicalFPP.SectionFourContentLeviFactorAction
import ClassicalFPP.SectionFourOriginalGradedLevi

/-! Actual Cartan coordinates of an original signed-content unitary factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "L" => originalRotationLeviLie n c
local notation "h" => originalNativeFullCartan n
local notation "I" => ContentLeviLevelAxes n c a
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)

/-- The native factor sends an actual original real Cartan parameter
to the signed diagonal in its defining representation. -/
theorem originalContentLeviFactorLie_parameter (v : Fin n → ℝ) (Y : L)
    (hY : Y.val = originalNativeParameterElement n v) :
    originalContentLeviFactorLie n c a ha Y =
      Matrix.diagonal (fun i : I ↦ (c i.val / a : ℂ) * (v i.val : ℂ)) := by
  ext i k
  rw [originalContentLeviFactorLie_entry, hY, originalNativeParameterElement_matrix]
  by_cases hik : i = k
  · subst k
    norm_num [weightedRotation, Matrix.fromBlocks, Matrix.smul_apply, Matrix.diagonal_apply,
      Complex.ext_iff] <;> ring
  · have hki : k.val ≠ i.val := fun he ↦ hik (Subtype.ext he.symm)
    simp [weightedRotation, Matrix.fromBlocks, Matrix.smul_apply, Matrix.diagonal_apply,
      hik, hki, Ne.symm hki]

private def factorFullCartanBasis : Module.Basis (Fin n) ℂ h :=
  (Pi.basisFun ℂ (Fin n)).map (originalNativeFullCartanCoordinates n).symm

private theorem factorFullCartanBasis_parameter (k : Fin n) :
    factorFullCartanBasis n k = originalNativeFullCartanParameter n (Pi.single k 1) := by
  apply (originalNativeFullCartanCoordinates n).injective
  change (originalNativeFullCartanCoordinates n)
    ((originalNativeFullCartanCoordinates n).symm ((Pi.basisFun ℂ (Fin n)) k)) = _
  rw [(originalNativeFullCartanCoordinates n).apply_symm_apply,
    originalNativeFullCartanCoordinates_parameter]
  ext i
  by_cases hi : i = k <;> simp [Pi.basisFun_apply, Pi.single_apply, hi]

/-- The native factor Cartan square is computed on the actual full
complex Cartan, including its central coordinate. -/
theorem originalContentLeviFactorLie_fullCartan (H : h) :
    originalContentLeviFactorLie n c a ha ((j) H) =
      Matrix.diagonal (fun i : I ↦
        (c i.val / a : ℂ) * originalNativeFullCartanCoordinates n H i.val) := by
  ext i k
  let f : h →ₗ[ℂ] ℂ :=
    ((LinearMap.proj k).comp (LinearMap.proj i)).comp
      ((originalContentLeviFactorLie n c a ha).toLinearMap.comp (j).toLinearMap)
  let g : h →ₗ[ℂ] ℂ := if i = k then
      (c i.val / a : ℂ) • ((LinearMap.proj i.val).comp
        (originalNativeFullCartanCoordinates n).toLinearMap) else 0
  have he : f = g := by
    apply (factorFullCartanBasis n).ext
    intro b
    have hm := originalContentLeviFactorLie_parameter n c a ha (Pi.single b 1)
      ((j) (factorFullCartanBasis n b))
      (congrArg Subtype.val (factorFullCartanBasis_parameter n b))
    change originalContentLeviFactorLie n c a ha ((j) (factorFullCartanBasis n b)) i k = _
    rw [hm]
    by_cases hik : i = k
    · subst k
      simp only [g, if_pos rfl, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [factorFullCartanBasis_parameter]
      exact (congrArg (fun z : ℂ ↦ (c i.val / a : ℂ) * z)
        (congrFun (originalNativeFullCartanCoordinates_parameter n (Pi.single b 1)) i.val)).symm
    · simp only [g, if_neg hik, LinearMap.zero_apply]
      exact Matrix.diagonal_apply_ne _ hik
  have hentry := LinearMap.congr_fun he H
  change originalContentLeviFactorLie n c a ha ((j) H) i k = _ at hentry
  by_cases hik : i = k
  · subst k
    simpa only [g, if_pos rfl, Matrix.diagonal_apply_eq, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe, smul_eq_mul] using hentry
  · simpa only [g, if_neg hik, Matrix.diagonal_apply_ne _ hik,
      LinearMap.zero_apply] using hentry

end ClassicalFPP.SectionFour
