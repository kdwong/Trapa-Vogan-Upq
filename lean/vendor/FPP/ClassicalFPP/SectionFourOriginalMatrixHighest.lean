import ClassicalFPP.SectionFourOriginalCompactTypes

/-! The original rational compact highest weights in the actual
general linear matrix differential. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "F" => originalNativeCompactLieEquiv n
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "h" => originalNativeCompactCartan n

/-- Every strictly upper matrix unit is a positive root vector for the
original compact Cartan, under the proved native Lie isomorphism. -/
theorem originalNativeMatrixUnit_mem_positive (i j : Fin n) (hij : i < j) :
    (F).symm (Matrix.single i j 1) ∈ positiveRootSubalgebra (h) (D).positiveElement := by
  obtain ⟨α, hα⟩ := exists_originalNativeCompact_root_of_pair n i j hij.ne
  have he : (originalNativeCompactRootPair n α).val = (i, j) := by
    apply Prod.ext
    · exact (originalNativeCompact_root_pair_unique n
        (originalNativeCompactRootPair n α).property.1
        (fun H ↦ ((originalNativeCompactRootPair n α).property.2 H).symm.trans (hα H))).1
    · exact (originalNativeCompact_root_pair_unique n
        (originalNativeCompactRootPair n α).property.1
        (fun H ↦ ((originalNativeCompactRootPair n α).property.2 H).symm.trans (hα H))).2
  have hp : 0 < (α.1 (D).positiveElement).re := by
    apply (originalNativeCompactPositiveElement_positive_iff n α).mpr
    exact he ▸ hij
  apply LieSubmodule.mem_iSup_of_mem α.1.toLinear
  apply LieSubmodule.mem_iSup_of_mem hp
  have hw : (α.1 : h → ℂ) =
      fun H ↦ (F) H.val i i - (F) H.val j j := funext hα
  change (F).symm (Matrix.single i j 1) ∈ rootSpace (h) (fun H ↦ α.1 H)
  rw [hw]
  apply (originalNativeCompact_rootSpace_iff n i j hij.ne _).mpr
  exact ⟨1, (F).apply_symm_apply _⟩

/-- The original highest-vector equations imply the ordinary matrix
highest-vector equations, with the identical vector and weight. -/
theorem originalCompactMatrixAction_hasHighestWeight_complex
    (δ : CompactType A₀) (μ : Fin n → ℂ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight n μ)) :
    ∃ v : Fin δ.dim → ℂ, v ≠ 0 ∧
      (∀ a : Fin n → ℂ, originalCompactMatrixAction n δ.action (Matrix.diagonal a) v =
        (∑ k, μ k * a k) • v) ∧
      ∀ i j : Fin n, i < j →
        originalCompactMatrixAction n δ.action (Matrix.single i j 1) v = 0 := by
  obtain ⟨v, hv, hcart, hpos⟩ := hδ
  letI := δ.action
  have hact (Y : (P).k) :
      originalCompactMatrixAction n δ.action ((F) Y) v =
        TauCeti.Comodule.coactComponent
          (tangentFunctional A (originalCompactTangentEquiv n Y)) v := by
    simp only [originalCompactMatrixAction, LieHom.comp_apply,
      LieEquiv.trans_apply, LieEquiv.coe_toLieHom,
      LieEquiv.symm_apply_apply]
    rfl
  have hb (k : Fin n) :
      originalCompactMatrixAction n δ.action (Matrix.diagonal (Pi.single k 1)) v =
        μ k • v := by
    rw [← originalNativeCompactCartanBasis_matrix n k, hact]
    have he := hcart (originalNativeCompactCartanBasis n k)
    change TauCeti.Comodule.coactComponent
      (tangentFunctional A (originalCompactTangentEquiv n
        (originalNativeCompactCartanBasis n k).val)) v = _ at he
    have hw : originalNativeCompactWeight n μ
        (originalNativeCompactCartanBasis n k) = μ k :=
      congrFun (originalNativeCompactWeight_coordinates n μ) k
    exact hw ▸ he
  refine ⟨v, hv, ?_, ?_⟩
  · intro a
    have he : Matrix.diagonal a =
        ∑ k : Fin n, a k • Matrix.diagonal (Pi.single k 1) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.sum_apply, Matrix.smul_apply, Pi.single_apply]
      · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, hij]
    rw [he, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, hb, smul_smul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
  · intro i j hij
    let Y := (F).symm (Matrix.single i j 1)
    have hY := originalNativeMatrixUnit_mem_positive n i j hij
    have he := hpos ⟨Y, hY⟩
    rw [← (F).apply_symm_apply (Matrix.single i j 1), hact]
    exact he

/-- The integral specialization of the native matrix criterion. -/
theorem originalCompactMatrixAction_hasHighestWeight
    (δ : CompactType A₀) (μ : Fin n → ℤ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))) :
    ∃ v : Fin δ.dim → ℂ, v ≠ 0 ∧
      (∀ a : Fin n → ℂ, originalCompactMatrixAction n δ.action (Matrix.diagonal a) v =
        (∑ k, (μ k : ℂ) * a k) • v) ∧
      ∀ i j : Fin n, i < j →
        originalCompactMatrixAction n δ.action (Matrix.single i j 1) v = 0 :=
  originalCompactMatrixAction_hasHighestWeight_complex n δ _ hδ

/-- The compact-to-matrix highest-weight comparison required by the
general tensor-product occurrence theorem. -/
theorem originalCompactType_matrixHighestWeight {m : ℕ}
    (δ : CompactType (compactSymplecticCoordinateAlgebra (m + 1)))
    (μ : Fin (m + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (m + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (m + 1) (fun i ↦ (μ i : ℂ)))) :
    MatrixActionHasHighestWeight (originalCompactMatrixAction (m + 1) δ.action) μ :=
  originalCompactMatrixAction_hasHighestWeight (m + 1) δ μ hδ

end ClassicalFPP.SectionFour
