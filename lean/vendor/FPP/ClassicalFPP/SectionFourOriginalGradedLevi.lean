import ClassicalFPP.SectionFourOriginalProjectionUniqueness
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
import Mathlib.LinearAlgebra.Projection

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ 𝔱
local notation "C" => originalNativeSymplecticMatrixCoordinates n

def originalRealCompactRotation (c : Fin n → ℝ) : (P).kReal :=
  ⟨originalRealCartanRotation n c, by
    apply (mem_fixedLieSubalgebra (P).theta _).mpr
    change symplecticNegativeTranspose (originalRealCartanRotation n c) = originalRealCartanRotation n c
    exact Subtype.ext (originalRealCartanRotation_skew n c)⟩

theorem originalFullGrading_imaginary_compact (c : Fin n → ℝ) :
    (originalNativeFullCartanParameter n c).val =
      Complex.I ⊗ₜ[ℝ] (originalRealCompactRotation n c : g₀) := rfl

theorem originalNativeFullCartan_lie_eq_zero (H T : 𝔱) : ⁅H.val, T.val⁆ = (0 : g) := by
  have hz : (C).lie ⁅H.val, T.val⁆ = 0 := by
    apply Subtype.ext
    exact (congrArg (fun X : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ X.val)
      ((C).lie.map_lie H.val T.val)).trans
        (matrix_lie_eq_zero_of_isDiag H.property T.property)
  exact (C).lie.injective (hz.trans (map_zero (C).lie).symm)

/-- The grading action is a homomorphism of modules for the actual
original full Cartan. -/
def originalFullGradingAction (c : Fin n → ℝ) : g →ₗ⁅ℂ,𝔱⁆ g where
  toLinearMap := LieAlgebra.ad ℂ g (originalNativeFullCartanParameter n c).val
  map_lie' := by
    intro T X
    change ⁅(originalNativeFullCartanParameter n c).val, ⁅T.val, X⁆⁆ =
      ⁅T.val, ⁅(originalNativeFullCartanParameter n c).val, X⁆⁆
    rw [leibniz_lie, originalNativeFullCartan_lie_eq_zero, zero_lie, zero_add]

abbrev originalGradedLevi (c : Fin n → ℝ) : LieSubalgebra ℂ g :=
  originalRotationLeviLie n c

abbrev originalGradedParabolic (c : Fin n → ℝ) : LieSubalgebra ℂ g :=
  nonnegativeRootSubalgebra (𝔱) (originalNativeFullCartanParameter n c)

abbrev originalGradedRadical (c : Fin n → ℝ) : LieSubalgebra ℂ g :=
  positiveRootSubalgebra (𝔱) (originalNativeFullCartanParameter n c)

theorem originalFullGradingAction_kernel (c : Fin n → ℝ) :
    (originalFullGradingAction n c).ker.toSubmodule = (originalGradedLevi n c).toSubmodule := by
  ext X
  change ⁅(originalNativeFullCartanParameter n c).val, X⁆ = 0 ↔ X ∈ originalRotationLeviLie n c
  exact originalNativeParameterElement_centralizer n c X

private theorem full_weight_grading_real (c : Fin n → ℝ) (χ : W)
    (hχ : rootSpace (𝔱) (χ : 𝔱 → ℂ) ≠ ⊥) :
    (χ (originalNativeFullCartanParameter n c)).im = 0 := by
  by_cases hz : χ = 0
  · simp [hz]
  · let w : Weight ℂ 𝔱 g := ⟨χ, hχ⟩
    have hw : w.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    let α : (𝔱).root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    exact originalNativeFull_root_grading_real n α c

/-- The original rotation Levi is exactly the zero-grade sum of the
original generalized root spaces, including the Cartan contribution. -/
theorem originalGradedLevi_zero_root_sum (c : Fin n → ℝ) :
    (originalGradedLevi n c).toSubmodule =
      ⨆ χ : W, ⨆ (_ : (χ (originalNativeFullCartanParameter n c)).re = 0),
        (rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule := by
  let T := (originalFullGradingAction n c).ker
  apply le_antisymm
  · rw [← originalFullGradingAction_kernel]
    change T.toSubmodule ≤ _
    rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := T)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ X hX ↦ ?_
    by_cases hx : X = 0
    · exact hx.symm ▸ Submodule.zero_mem _
    · have hzero : ⁅(originalNativeFullCartanParameter n c).val, X⁆ = 0 := hX.1
      have he := IsKilling.lie_eq_smul_of_mem_rootSpace hX.2 (originalNativeFullCartanParameter n c)
      have hz : χ (originalNativeFullCartanParameter n c) = 0 :=
        (smul_eq_zero.mp (he.symm.trans hzero)).resolve_right hx
      have hgrade : ((χ.toLinear : W) (originalNativeFullCartanParameter n c)).re = 0 := by
        change (χ (originalNativeFullCartanParameter n c)).re = 0
        rw [hz, Complex.zero_re]
      have hle : (rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule ≤
          ⨆ a : W, ⨆ (_ : (a (originalNativeFullCartanParameter n c)).re = 0),
            (rootSpace (𝔱) (a : 𝔱 → ℂ)).toSubmodule :=
        le_iSup_of_le (χ.toLinear : W) (le_iSup_of_le hgrade le_rfl)
      exact hle hX.2
  · refine iSup_le fun χ ↦ iSup_le fun hgrade X hX ↦ ?_
    by_cases hx : X = 0
    · exact hx.symm ▸ (originalGradedLevi n c).zero_mem
    · have hχ : rootSpace (𝔱) (χ : 𝔱 → ℂ) ≠ ⊥ := by
        intro hz
        have hXr : X ∈ rootSpace (𝔱) (χ : 𝔱 → ℂ) := hX
        rw [hz] at hXr
        exact hx (by simpa only [LieSubmodule.mem_bot] using hXr)
      let w : Weight ℂ 𝔱 g := ⟨χ, hχ⟩
      have he : χ (originalNativeFullCartanParameter n c) = 0 :=
        Complex.ext hgrade (full_weight_grading_real n c χ hχ)
      apply (originalNativeParameterElement_centralizer n c X).mp
      exact (IsKilling.lie_eq_smul_of_mem_rootSpace
        (show X ∈ rootSpace (𝔱) (w : 𝔱 → ℂ) from hX)
        (originalNativeFullCartanParameter n c)).trans (by
          change χ (originalNativeFullCartanParameter n c) • X = 0
          rw [he, zero_smul])

private theorem full_root_sum_eq_cartan_sup (p : W → Prop) (hp : p 0) :
    (⨆ χ : W, ⨆ (_ : p χ), (rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule) =
      (𝔱).toSubmodule ⊔ ⨆ α : (𝔱).root, ⨆ (_ : p α.1.toLinear),
        (rootSpace (𝔱) (α.1 : 𝔱 → ℂ)).toSubmodule := by
  have hzero : (rootSpace (𝔱) (0 : 𝔱 → ℂ)).toSubmodule = (𝔱).toSubmodule := by
    rw [rootSpace_zero_eq]
    rfl
  apply le_antisymm
  · refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
    by_cases hz : χ = 0
    · subst χ
      exact hzero.le.trans le_sup_left
    · by_cases hR : rootSpace (𝔱) (χ : 𝔱 → ℂ) = ⊥
      · simp only [hR, LieSubmodule.bot_toSubmodule, bot_le]
      · let w : Weight ℂ 𝔱 g := ⟨χ, hR⟩
        have hw : w.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
        let α : (𝔱).root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
        exact le_sup_of_le_right (le_iSup_of_le α (le_iSup_of_le hχ le_rfl))
  · refine sup_le ?_ (iSup_le fun α ↦ iSup_le fun hα ↦ ?_)
    · rw [← hzero]
      exact le_iSup_of_le 0 (le_iSup_of_le hp le_rfl)
    · exact le_iSup_of_le α.1.toLinear (le_iSup_of_le hα le_rfl)

theorem originalGradedParabolic_root_space (c : Fin n → ℝ) :
    (originalGradedParabolic n c).toSubmodule =
      (𝔱).toSubmodule ⊔ ⨆ α : (𝔱).root,
        ⨆ (_ : 0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re),
          (rootSpace (𝔱) (α.1 : 𝔱 → ℂ)).toSubmodule := by
  change (⨆ χ : W, ⨆ (_ : 0 ≤ (χ (originalNativeFullCartanParameter n c)).re),
    rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule = _
  simp only [LieSubmodule.iSup_toSubmodule]
  exact full_root_sum_eq_cartan_sup n
    (fun χ : W ↦ 0 ≤ (χ (originalNativeFullCartanParameter n c)).re) (by simp)

theorem originalGradedLevi_root_space (c : Fin n → ℝ) :
    (originalGradedLevi n c).toSubmodule =
      (𝔱).toSubmodule ⊔ ⨆ α : (𝔱).root,
        ⨆ (_ : (α.1 (originalNativeFullCartanParameter n c)).re = 0),
          (rootSpace (𝔱) (α.1 : 𝔱 → ℂ)).toSubmodule := by
  rw [originalGradedLevi_zero_root_sum]
  exact full_root_sum_eq_cartan_sup n
    (fun χ : W ↦ (χ (originalNativeFullCartanParameter n c)).re = 0) (by simp)

theorem originalGradedLevi_le_parabolic (c : Fin n → ℝ) :
    originalGradedLevi n c ≤ originalGradedParabolic n c := by
  change (originalGradedLevi n c).toSubmodule ≤ (originalGradedParabolic n c).toSubmodule
  rw [originalGradedLevi_zero_root_sum]
  change _ ≤ (⨆ χ : W, ⨆ (_ : 0 ≤ (χ (originalNativeFullCartanParameter n c)).re),
    rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule
  simp only [LieSubmodule.iSup_toSubmodule]
  exact iSup_le fun χ ↦ iSup_le fun hχ ↦
    le_iSup_of_le χ (le_iSup_of_le (le_of_eq hχ.symm) le_rfl)

theorem originalFullCartan_le_gradedLevi (c : Fin n → ℝ) : (𝔱) ≤ originalGradedLevi n c := by
  intro H hH
  exact (originalNativeParameterElement_centralizer n c H).mp
    (originalNativeFullCartan_lie_eq_zero n (originalNativeFullCartanParameter n c) ⟨H, hH⟩)

/-- The actual original nonnegative parabolic is the vector-space sum
of its actual rotation Levi and positive radical. -/
theorem originalGradedParabolic_levi_sup_radical (c : Fin n → ℝ) :
    (originalGradedParabolic n c).toSubmodule =
      (originalGradedLevi n c).toSubmodule ⊔ (originalGradedRadical n c).toSubmodule := by
  rw [originalGradedLevi_zero_root_sum]
  change (⨆ χ : W, ⨆ (_ : 0 ≤ (χ (originalNativeFullCartanParameter n c)).re),
      rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule =
    _ ⊔ (⨆ χ : W, ⨆ (_ : 0 < (χ (originalNativeFullCartanParameter n c)).re),
      rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule
  simp only [LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
    by_cases hz : (χ (originalNativeFullCartanParameter n c)).re = 0
    · exact le_sup_of_le_left (le_iSup_of_le χ (le_iSup_of_le hz le_rfl))
    · exact le_sup_of_le_right (le_iSup_of_le χ (le_iSup_of_le (lt_of_le_of_ne hχ (Ne.symm hz)) le_rfl))
  · refine sup_le (iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_)
      (iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_)
    · exact le_iSup_of_le χ (le_iSup_of_le (le_of_eq hχ.symm) le_rfl)
    · exact le_iSup_of_le χ (le_iSup_of_le (le_of_lt hχ) le_rfl)

theorem originalContentGrading_adapted (μ : Fin n → ℤ) (hμ : Antitone μ) (α : (𝔱).root)
    (hα : (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α) :
    0 ≤ (α.1 (originalNativeFullCartanParameter n (signedContent μ))).re :=
  (originalLowest_signedContent_projection n μ hμ).1 α
    (((originalLowestPositiveCartan n μ hμ).rootBase_isPos_iff α).mp hα)

end ClassicalFPP.SectionFour
