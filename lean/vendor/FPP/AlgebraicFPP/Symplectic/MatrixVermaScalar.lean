import AlgebraicFPP.Symplectic.MatrixVermaRelations
import ClassicalFPP.MatrixLowerCartanProjection
import ClassicalFPP.SectionFourMatrixShiftedCharacter

/-! The scalar determined by the matrix Cartan projection satisfies
the defining relations of the Verma module. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem matrix_central_relation (η : Fin n → ℂ) (z : Subalgebra.center ℂ U) :
    z.val - algebraMap ℂ U (matrixCartanEvaluation n η (lowerCartanProjection n z)) ∈
      matrixHighestWeightRelations η := by
  obtain ⟨f,hf⟩ := matrix_relations_lift n η
  let N := LinearMap.ker f
  let H := matrixDiagonalHeight n
  let u := compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η) 1
  let v := N.mkQ u
  have hv : (ι (H : M) : U) • v = matrixRowWeight n η H • v :=
    matrixVerma_quotient_generator_action n η N
      ((matrixDiagonalLie n).inclusion (matrixDiagonal_le_upper n) H)
  have hz : (ι (H : M) : U) • (z.val • v) = matrixRowWeight n η H • (z.val • v) := by
    rw [← mul_smul,Subalgebra.mem_center_iff.mp z.property,mul_smul,hv,smul_comm]
  obtain ⟨c,hc⟩ := matrixVerma_quotient_highest_line n η N (z.val • v) hz
  have hn : (z.val - algebraMap ℂ U c) • u ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change N.mkQ ((z.val - algebraMap ℂ U c) • u) = 0
    rw [map_smul,sub_smul,algebraMap_smul,sub_eq_zero]
    exact hc
  have hmem : z.val - algebraMap ℂ U c ∈ matrixHighestWeightRelations η := by
    have h := LinearMap.mem_ker.mp hn
    change f ((z.val - algebraMap ℂ U c) • u) = 0 at h
    have he : f u = (matrixHighestWeightRelations η).mkQ 1 := hf
    rw [map_smul,he,← (matrixHighestWeightRelations η).mkQ.map_smul,smul_eq_mul,mul_one] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  rw [← matrix_central_relation_scalar_eq n η _ (lowerCartanProjection_spec n) z c hmem]
  exact hmem

theorem unitaryMatrixInfinitesimalCharacter_of_projection
    {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
    (X : Representations.{0} P) (Λ : Fin (p + q) → ℝ)
    (h : HasInfinitesimalCharacter (C.matrixAction X)
      (matrixShiftedCartanCharacter (p + q) (lowerCartanProjection (p + q)) (fun i ↦ (Λ i : ℂ)))) :
    C.HasMatrixInfinitesimalCharacter X Λ := by
  let η (i : Fin (p + q)) := (Λ i : ℂ) - matrixStandardRho (p + q) i
  exact ⟨matrixHighestWeightRelations_one_not_mem _ η,
    fun z ↦ ⟨_,matrix_central_relation _ η z,h z⟩⟩

end ClassicalFPP.SectionFour
