import ClassicalFPP.SectionFourParabolicMatrixDerivedWeights
import ClassicalFPP.SectionFourMatrixHighestComparison

/-! Normalized matrix roots and coroots in the actual semisimple derived Levi. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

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

include hr

private theorem matrixUnit_mem_derived (i j : Fin n) (hij : i ≠ j) :
    (f) (Matrix.single i j 1) ∈ Q.leviDerived := by
  have hb : ⁅(f) (matrixDiagonalUnit n i).val, (f) (Matrix.single i j 1)⁆ =
      (f) (Matrix.single i j 1) := by
    rw [← LieHom.map_lie, matrixDiagonal_lie_single]
    have he : matrixDiagonalDifference n i j (matrixDiagonalUnit n i) = 1 := by
      simp [matrixDiagonalDifference_apply, matrixDiagonalUnit_coe, Matrix.single_apply, hij, hij.symm]
    rw [he, one_smul]
  have hm : ⁅(f) (matrixDiagonalUnit n i).val, (f) (Matrix.single i j 1)⁆ ∈ Q.leviDerived := by
    change ⁅_, _⁆ ∈ derivedSeriesOfIdeal ℂ Q.l (0 + 1) ⊤
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  rwa [hb] at hm

private def derivedMatrixUnit (i j : Fin n) (hij : i ≠ j) : Q.leviDerived :=
  ⟨(f) (Matrix.single i j 1), matrixUnit_mem_derived Q n e r hr i j hij⟩

private theorem derivedMatrixUnit_ne_zero (i j : Fin n) (hij : i ≠ j) :
    derivedMatrixUnit Q n e r hr i j hij ≠ 0 := by
  intro he
  have hz := congrArg (fun x : Q.leviDerived ↦ (e.symm x.val).1 i j) he
  change (e.symm (e (Matrix.single i j 1, 0))).1 i j = (e.symm 0).1 i j at hz
  simp only [LieEquiv.symm_apply_apply, map_zero, Prod.fst_zero, Matrix.zero_apply,
    Matrix.single_apply_same] at hz
  exact one_ne_zero hz

private theorem derivedMatrixUnit_weight (i j : Fin n) (hij : i ≠ j)
    (H : Q.leviDerivedCartan) :
    ⁅(H : Q.leviDerived), derivedMatrixUnit Q n e r hr i j hij⁆ =
      (productMatrixDerivedCoordinateWeight Q n r i - productMatrixDerivedCoordinateWeight Q n r j) H •
        derivedMatrixUnit Q n e r hr i j hij := by
  apply Subtype.ext
  apply e.symm.injective
  change e.symm ⁅((H : Q.leviDerived) : Q.l), e (Matrix.single i j 1, 0)⁆ =
    e.symm (_ • e (Matrix.single i j 1, 0))
  rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, map_smul, LieEquiv.symm_apply_apply]
  have hH : (e.symm ((H : Q.leviDerived) : Q.l)).1 =
      (r (Q.leviDerivedCartanInclusion H)).val :=
    (DFunLike.congr_fun hr (Q.leviDerivedCartanInclusion H)).symm
  apply Prod.ext
  · change ⁅(e.symm ((H : Q.leviDerived) : Q.l)).1, Matrix.single i j 1⁆ = _
    rw [hH, matrixDiagonal_lie_single]
    rfl
  · change ⁅(e.symm ((H : Q.leviDerived) : Q.l)).2, (0 : S)⁆ = _ • (0 : S)
    rw [lie_zero, smul_zero]

/-- Coordinate differences are actual derived roots and the matrix coroot lifts
are their normalized coroots. Killing nondegeneracy is used only on the derived Levi. -/
theorem exists_productMatrixDerivedRoot_coroot (i j : Fin n) (hij : i ≠ j) :
    ∃ α : Q.leviDerivedCartan.root,
      (α.val : Module.Dual ℂ Q.leviDerivedCartan) =
        productMatrixDerivedCoordinateWeight Q n r i - productMatrixDerivedCoordinateWeight Q n r j ∧
      IsKilling.coroot α.val = productMatrixDerivedCoroot Q n e r hr i j hij := by
  let α := productMatrixDerivedCoordinateWeight Q n r i - productMatrixDerivedCoordinateWeight Q n r j
  let C := productMatrixDerivedCoroot Q n e r hr i j hij
  let E := derivedMatrixUnit Q n e r hr i j hij
  let F := derivedMatrixUnit Q n e r hr j i hij.symm
  have hαC : α C = 2 := by
    change matrixDiagonalDifference n i j (r (Q.leviDerivedCartanInclusion C)) = 2
    rw [productMatrixDerivedCoroot_projection]
    exact matrixDiagonalDifference_coroot n i j hij
  have hα : α ≠ 0 := by
    intro he
    have hh := LinearMap.congr_fun he C
    rw [hαC, LinearMap.zero_apply] at hh
    exact two_ne_zero hh
  have hE (H : Q.leviDerivedCartan) : ⁅(H : Q.leviDerived), E⁆ = α H • E :=
    derivedMatrixUnit_weight Q n e r hr i j hij H
  have hF (H : Q.leviDerivedCartan) : ⁅(H : Q.leviDerived), F⁆ = (-α H) • F := by
    have he := derivedMatrixUnit_weight Q n e r hr j i hij.symm H
    simpa only [α, LinearMap.sub_apply, neg_sub] using he
  obtain ⟨β, hβ⟩ := exists_root_of_nonzero_root_eigenvector Q.leviDerivedCartan α hα E
    (derivedMatrixUnit_ne_zero Q n e r hr i j hij) hE
  have ht : IsSl2Triple (C : Q.leviDerived) E F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he
      have hzero : C = 0 := Subtype.ext he
      rw [hzero, map_zero] at hαC
      norm_num at hαC
    · apply Subtype.ext
      change ⁅(f) (Matrix.single i j 1), (f) (Matrix.single j i 1)⁆ = (f) (matrixCoroot n i j).val
      rw [← LieHom.map_lie, matrixCoroot_coe]
      exact congrArg (f) (TauCeti.isSl2Triple_matrix_single i j hij).lie_e_f
    · have he := hE C
      rw [hαC] at he
      simpa only [two_smul] using he
    · have he := hF C
      rw [hαC] at he
      simpa only [neg_smul, two_smul] using he
  have hEβ : E ∈ rootSpace Q.leviDerivedCartan β.val := by
    apply weightSpace_le_genWeightSpace
    rw [mem_weightSpace]
    intro H
    change ⁅(H : Q.leviDerived), E⁆ = β.val H • E
    have hh : β.val H = α H := LinearMap.congr_fun hβ H
    rw [hh]
    exact hE H
  have hFβ : F ∈ rootSpace Q.leviDerivedCartan (-β.val) := by
    apply weightSpace_le_genWeightSpace
    rw [mem_weightSpace]
    intro H
    change ⁅(H : Q.leviDerived), F⁆ = (-β.val H) • F
    have hh : β.val H = α H := LinearMap.congr_fun hβ H
    rw [hh]
    exact hF H
  refine ⟨β, hβ, ?_⟩
  exact Subtype.ext (ht.h_eq_coroot
    (Q.leviDerivedCartan.isNonZero_coe_root β) hEβ hFβ).symm

end ClassicalFPP.SectionFour
