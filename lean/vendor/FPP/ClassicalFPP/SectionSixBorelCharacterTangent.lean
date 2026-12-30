import ClassicalFPP.SectionSixBorelCompactCharacter
import ClassicalFPP.SectionSixBorelCompactWeights

/-! Compatibility of the constructed rational compact character with
the full normalized Borel Lie character. -/

noncomputable section
open Matrix Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionFour

private def groupLikeTangentHom {D : Type*} [CommRing D] [HopfAlgebra ℂ D]
    (Z : AlgebraicGroupLieAlgebra ℂ D) : GroupLike ℂ D →* Multiplicative ℂ where
  toFun c := Multiplicative.ofAdd (tangentFunctional D Z (c : D))
  map_one' := by
    change tangentFunctional D Z 1 = 0
    have h := tangentFunctional_mul Z (1 : D) 1
    simp only [one_mul, ← Bialgebra.counitAlgHom_apply, map_one, mul_one, one_mul] at h
    linear_combination -h
  map_mul' c c' := by
    change tangentFunctional D Z ((c : D) * (c' : D)) =
      tangentFunctional D Z (c : D) + tangentFunctional D Z (c' : D)
    rw [tangentFunctional_mul, c.isGroupLikeElem_val.counit_eq_one,
      c'.isGroupLikeElem_val.counit_eq_one, one_mul, mul_one]

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)
local notation "M" => UnitaryMatrixLie p q

theorem unitaryBorelCompactCharacter_tangent (hD : AlgebraicPointsSeparate D)
    (a : Fin (p + q) → ℤ) (Z : AlgebraicGroupLieAlgebra ℂ D) :
    tangentFunctional D Z (unitaryBorelCompactCharacter Q hD a : D) =
      ∑ i, (a i : ℂ) * tangentFunctional D Z (unitaryInducingCartanGroupLike Q hD i : D) := by
  change (groupLikeTangentHom Z (∏ i, unitaryInducingCartanGroupLike Q hD i ^ a i)).toAdd = _
  rw [map_prod]
  simp only [toAdd_prod, map_zpow, toAdd_zpow]
  change (∑ i, a i • tangentFunctional D Z (unitaryInducingCartanGroupLike Q hD i : D)) = _
  simp only [zsmul_eq_mul]

private theorem unitaryBorel_original_tangent (Z : AlgebraicGroupLieAlgebra ℂ D) :
    ∃ Z₀ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀),
      tangentFunctional (ℂ ⊗[ℝ] A₀) Z₀ =
        (tangentFunctional D Z).comp (Q.cartanRestriction.comp Q.restriction).toCoalgHom.toLinearMap ∧
      ((Q.borelPair.inclusion Z : Q.borel) : g) = P.inclusion Z₀ := by
  obtain ⟨j₁, hf₁, hi₁⟩ := Q.ambient_restriction.1
  obtain ⟨j₂, hf₂, hi₂⟩ := Q.split_restriction.1
  refine ⟨j₁ (j₂ Z), ?_, ?_⟩
  · apply LinearMap.ext
    intro a
    exact (LinearMap.congr_fun (hf₁ (j₂ Z)) a).trans
      (LinearMap.congr_fun (hf₂ Z) (Q.restriction a))
  · have hb := DFunLike.congr_fun Q.borel_inclusion.1 Z
    have hs := DFunLike.congr_fun hi₂ Z
    have hl := DFunLike.congr_fun Q.levi_inclusion.1 (j₂ Z)
    have ha := DFunLike.congr_fun hi₁ (j₂ Z)
    change (LieSubalgebra.inclusion Q.borel_le) (Q.borelPair.inclusion Z) = Q.splitLeviPair.inclusion Z at hb
    change Q.leviPair.inclusion (j₂ Z) = Q.splitLeviPair.inclusion Z at hs
    change (Q.leviPair.inclusion (j₂ Z) : g) = Q.ambientPair.inclusion (j₂ Z) at hl
    change P.inclusion (j₁ (j₂ Z)) = Q.ambientPair.inclusion (j₂ Z) at ha
    exact (congrArg (fun x : Q.levi ↦ (x : g)) hb).trans
      ((congrArg (fun x : Q.levi ↦ (x : g)) hs).symm.trans (hl.trans ha.symm))

private theorem linearMap_splitCompactMatrix (l : (ℂ ⊗[ℝ] A₀) →ₗ[ℂ] ℂ) :
    (C.splitCompactMatrix Q.splitBasis).map l =
      (Q.splitBasis⁻¹ : M) * C.compactCoordinateMatrix.map l * (Q.splitBasis : M) := by
  unfold UnitaryMatrixCoordinates.splitCompactMatrix
  rw [Matrix.GeneralLinearGroup.coe_inv]
  ext i j
  change l (∑ k, (∑ r, (algebraMap ℂ (ℂ ⊗[ℝ] A₀) ((Q.splitBasis⁻¹ : M) i r)) *
    C.compactCoordinateMatrix r k) * algebraMap ℂ (ℂ ⊗[ℝ] A₀) ((Q.splitBasis : M) k j)) =
      ∑ k, (∑ r, (Q.splitBasis⁻¹ : M) i r * l (C.compactCoordinateMatrix r k)) * (Q.splitBasis : M) k j
  simp_rw [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  ring

private theorem unitaryCompactMatrix_tangent (Z : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) :
    C.compactCoordinateMatrix.map (tangentFunctional (ℂ ⊗[ℝ] A₀) Z) = C.lie (P.inclusion Z) := by
  rw [C.inclusion]
  ext i j
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    cases hj : finSumFinEquiv.symm j with
    | inl b => simp [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal, hi, hj]
    | inr b => simp [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal, hi, hj]
  | inr a =>
    cases hj : finSumFinEquiv.symm j with
    | inl b => simp [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal, hi, hj]
    | inr b => simp [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal, hi, hj]

/-- Differentiating an actual compact split coordinate gives exactly
the corresponding diagonal entry of the original Borel pair inclusion. -/
theorem unitaryInducingCartanGroupLike_tangent (hD : AlgebraicPointsSeparate D)
    (Z : AlgebraicGroupLieAlgebra ℂ D) (i : Fin (p + q)) :
    tangentFunctional D Z (unitaryInducingCartanGroupLike Q hD i : D) =
      unitarySplitBorelMatrix Q (Q.borelPair.inclusion Z) i i := by
  obtain ⟨Z₀, hf, hi⟩ := unitaryBorel_original_tangent Q Z
  change tangentFunctional D Z ((Q.cartanRestriction.comp Q.restriction)
    (C.splitCompactMatrix Q.splitBasis i i)) = _
  have hfi := LinearMap.congr_fun hf (C.splitCompactMatrix Q.splitBasis i i)
  change tangentFunctional (ℂ ⊗[ℝ] A₀) Z₀ (C.splitCompactMatrix Q.splitBasis i i) =
      tangentFunctional D Z ((Q.cartanRestriction.comp Q.restriction)
        (C.splitCompactMatrix Q.splitBasis i i)) at hfi
  rw [← hfi]
  have h := congrArg (fun T : M ↦ T i i)
    (linearMap_splitCompactMatrix Q (tangentFunctional (ℂ ⊗[ℝ] A₀) Z₀))
  rw [unitaryCompactMatrix_tangent, ← hi] at h
  exact h

theorem unitaryBorelCompactTangent_reflection (hD : AlgebraicPointsSeparate D)
    (Z : AlgebraicGroupLieAlgebra ℂ D) (i : Fin (p + q)) :
    unitarySplitBorelMatrix Q (Q.borelPair.inclusion Z) (unitarySplitReflection Q.order i)
        (unitarySplitReflection Q.order i) =
      unitarySplitBorelMatrix Q (Q.borelPair.inclusion Z) i i := by
  rw [← unitaryInducingCartanGroupLike_tangent Q hD Z,
    ← unitaryInducingCartanGroupLike_tangent Q hD Z]
  apply congrArg (tangentFunctional D Z)
  apply hD
  intro k
  exact unitaryInducingCartanCoordinate_reflection Q k i

/-- The rational compact character and the full normalized Borel Lie
character have precisely the same differential on the original pair. -/
theorem unitaryBorelCompactCharacter_normalized_tangent (hD : AlgebraicPointsSeparate D)
    (hd : d.IsValid) (a : Fin (p + q) → ℤ) (ha : HasUnitaryCompactExponents Q.order a)
    (Z : AlgebraicGroupLieAlgebra ℂ D) :
    unitaryNormalizedBorelDifferential Q (Q.borelPair.inclusion Z) =
      tangentFunctional D Z (unitaryBorelCompactCharacter Q hD a : D) := by
  rw [unitaryNormalizedBorelDifferential_apply,
    unitaryNormalizedInducing_compact_sum d hd Q.order a ha _ (unitaryBorelCompactTangent_reflection Q hD Z),
    unitaryBorelCompactCharacter_tangent]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitaryInducingCartanGroupLike_tangent]
  rfl

end ClassicalFPP.SectionSix
