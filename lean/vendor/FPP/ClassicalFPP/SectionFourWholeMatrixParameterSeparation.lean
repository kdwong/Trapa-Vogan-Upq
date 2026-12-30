import ClassicalFPP.SectionFourWholeMatrixLeviCharacter

/-! Separation of matrix infinitesimal parameters through their own derived Levi. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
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
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B) (n : ℕ)
  (e : Q.l ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
  (r : Q.C.h ≃ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r.toLieHom =
    e.toLieHom.comp (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "E" => lieEquivProdBot e.symm

include r hr

private theorem wholeMatrix_row (Λ : Fin n → ℂ) :
    productMatrixParameterRow Q n (E) r.toLieHom hr
      ((matrixRowWeight n Λ).comp r.toLinearMap) = Λ := by
  funext i
  change matrixRowWeight n Λ (r
    (productMatrixCartanInclusion Q n (E) r.toLieHom hr (matrixDiagonalUnit n i))) = Λ i
  have he := DFunLike.congr_fun (productMatrixCartanInclusion_projection Q n (E) r.toLieHom hr)
    (matrixDiagonalUnit n i)
  exact (congrArg (matrixRowWeight n Λ) he).trans (matrixRowWeight_diagonalUnit n Λ i)

/-- Two central characters of the same nonzero matrix module determine
the same shifted parameter multiset. The derived character is restricted
to this matrix Levi itself; its scalar center is retained separately. -/
theorem wholeMatrix_parameter_permutation
    (hNi : ∀ x : matrixLowerStrictLie n, e.symm x.val ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra, e (x : Q.l) ∈ matrixLowerStrictLie n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (Λ Μ : Fin n → ℂ)
    (π : Subalgebra.center ℂ (U (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie n))
    (hπ : IsMatrixLowerCartanProjection n π)
    (hΛ : HasInfinitesimalCharacter d
      ((matrixCartanEvaluation n (fun i ↦ Λ i - matrixStandardRho n i)).comp π))
    (hΜ : HasInfinitesimalCharacter d
      ((matrixCartanEvaluation n (fun i ↦ Μ i - matrixStandardRho n i)).comp π)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Λ (σ i) = Μ i := by
  obtain ⟨hΛD, hΛZ⟩ := wholeMatrix_derivedCharacter_and_center Q n e r hr hNi hNr d Λ π hπ hΛ
  obtain ⟨hΜD, hΜZ⟩ := wholeMatrix_derivedCharacter_and_center Q n e r hr hNi hNr d Μ π hπ hΜ
  have hD : Q.leviDerivedPositiveCartan.centralCharacter
      (((matrixRowWeight n Λ).comp r.toLinearMap).comp Q.leviDerivedCartanInclusion.toLinearMap) =
    Q.leviDerivedPositiveCartan.centralCharacter
      (((matrixRowWeight n Μ).comp r.toLinearMap).comp Q.leviDerivedCartanInclusion.toLinearMap) := by
    ext z
    exact smul_left_injective ℂ hv ((hΛD z v).symm.trans (hΜD z v))
  have hZ : ((matrixRowWeight n Λ).comp r.toLinearMap)
      (Q.leviCenterCartanInclusion (productMatrixScalarCenter Q n (E) r.toLieHom hr)) =
    ((matrixRowWeight n Μ).comp r.toLinearMap)
      (Q.leviCenterCartanInclusion (productMatrixScalarCenter Q n (E) r.toLieHom hr)) :=
    smul_left_injective ℂ hv ((hΛZ _ v).symm.trans (hΜZ _ v))
  obtain ⟨σ, hσ⟩ := productMatrixParameterRow_permutation_of_derivedCharacter_and_center
    Q n (E) r.toLieHom hr ((matrixRowWeight n Λ).comp r.toLinearMap)
      ((matrixRowWeight n Μ).comp r.toLinearMap) hD hZ
  rw [wholeMatrix_row Q n e r hr Λ, wholeMatrix_row Q n e r hr Μ] at hσ
  exact ⟨σ, hσ⟩

end ClassicalFPP.SectionFour
