import ClassicalFPP.SectionFiveQuaternionicPointSeparation

/-! The defining rational action of the original product compact group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix TauCeti.Comodule TauCeti.GeneralLinear Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "A" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] A
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)

private abbrev leftRestriction :=
  (productCoordinateInl (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)).comp
    (quaternionicCompactGeneralLinearRestriction p)

private abbrev rightRestriction :=
  (productCoordinateInr (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)).comp
    (quaternionicCompactGeneralLinearRestriction q)

private def compactProductIndices : Idx ≃ Fin (p + p) ⊕ Fin (q + q) :=
  (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

def quaternionicCompactProductMatrix : Matrix Idx Idx B :=
  (Matrix.fromBlocks ((genericMatrix ℂ (p + p)).map (leftRestriction p q).toAlgHom) 0 0
    ((genericMatrix ℂ (q + q)).map (rightRestriction p q).toAlgHom)).submatrix
      (compactProductIndices p q) (compactProductIndices p q)

private theorem productMatrix_comul (i j : Idx) :
    Coalgebra.comul (R := ℂ) (quaternionicCompactProductMatrix p q i j) =
      ∑ k, quaternionicCompactProductMatrix p q i k ⊗ₜ[ℂ] quaternionicCompactProductMatrix p q k j := by
  let e := compactProductIndices p q
  let T := Matrix.fromBlocks ((genericMatrix ℂ (p + p)).map (leftRestriction p q).toAlgHom) 0 0
    ((genericMatrix ℂ (q + q)).map (rightRestriction p q).toAlgHom)
  change Coalgebra.comul (T (e i) (e j)) = ∑ k, T (e i) (e k) ⊗ₜ[ℂ] T (e k) (e j)
  rw [e.sum_comp (fun k ↦ T (e i) k ⊗ₜ[ℂ] T k (e j))]
  generalize e i = i', e j = j'
  cases i' <;> cases j' <;>
    simp only [T, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.map_apply, Matrix.zero_apply, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      map_zero, Finset.sum_const_zero, add_zero, zero_add]
  · exact generalLinear_coefficient_comul (leftRestriction p q) _ _
  · exact generalLinear_coefficient_comul (rightRestriction p q) _ _

private theorem productMatrix_counit (i j : Idx) :
    Coalgebra.counit (R := ℂ) (quaternionicCompactProductMatrix p q i j) = if i = j then 1 else 0 := by
  let e := compactProductIndices p q
  let T : Matrix (Fin (p + p) ⊕ Fin (q + q)) (Fin (p + p) ⊕ Fin (q + q)) B :=
    Matrix.fromBlocks ((genericMatrix ℂ (p + p)).map (leftRestriction p q).toAlgHom) 0 0
      ((genericMatrix ℂ (q + q)).map (rightRestriction p q).toAlgHom)
  change Coalgebra.counit (T (e i) (e j)) = _
  have h (i j : Fin (p + p) ⊕ Fin (q + q)) :
      Coalgebra.counit (R := ℂ) (T i j) = if i = j then 1 else 0 := by
    cases i with
    | inl i => cases j with
      | inl j => simpa only [T, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Sum.inl.injEq,
          BialgHom.coe_toAlgHom]
          using generalLinear_coefficient_counit (leftRestriction p q) i j
      | inr j => exact map_zero (Coalgebra.counit : B →ₗ[ℂ] ℂ)
    | inr i => cases j with
      | inl j => exact map_zero (Coalgebra.counit : B →ₗ[ℂ] ℂ)
      | inr j => simpa only [T, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Sum.inr.injEq,
          BialgHom.coe_toAlgHom]
          using generalLinear_coefficient_counit (rightRestriction p q) i j
  simpa only [e.injective.eq_iff] using h (e i) (e j)

@[instance_reducible] def quaternionicCompactProductDefining : RationalRepresentation A (Idx → ℂ) :=
  definingMatrixComodule (quaternionicCompactProductMatrix p q)
    (productMatrix_comul p q) (productMatrix_counit p q)

theorem quaternionicCompactProductDefining_coefficients :
    rationalDefiningCoefficientMatrix (quaternionicCompactProductDefining p q) =
      quaternionicCompactProductMatrix p q :=
  definingMatrixComodule_coefficients _ _ _

theorem quaternionicCompactProductMatrix_blocks {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : B →ₗ[ℂ] S) :
    quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
      ((quaternionicCompactProductMatrix p q).map f) =
      Matrix.fromBlocks
        (toSymplecticBlocks p S ((quaternionicCompactUniversal p).val.map
          (f.comp (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
            (quaternionicCompactCoordinateAlgebra q)).toCoalgHom.toLinearMap))) 0 0
        (toSymplecticBlocks q S ((quaternionicCompactUniversal q).val.map
          (f.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
            (quaternionicCompactCoordinateAlgebra q)).toCoalgHom.toLinearMap))) := by
  have hp : (genericMatrix ℂ (p + p)).map (leftRestriction p q).toAlgHom =
      (quaternionicCompactUniversal p).val.map
        (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
          (quaternionicCompactCoordinateAlgebra q)).toAlgHom := by
    rw [leftRestriction, BialgHom.comp_toAlgHom, AlgHom.coe_comp,
      ← Matrix.map_map, quaternionicCompactGeneralLinearRestriction_matrix]
  have hq : (genericMatrix ℂ (q + q)).map (rightRestriction p q).toAlgHom =
      (quaternionicCompactUniversal q).val.map
        (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
          (quaternionicCompactCoordinateAlgebra q)).toAlgHom := by
    rw [rightRestriction, BialgHom.comp_toAlgHom, AlgHom.coe_comp,
      ← Matrix.map_map, quaternionicCompactGeneralLinearRestriction_matrix]
  unfold quaternionicCompactProductMatrix
  rw [hp, hq]
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;> first | rfl | exact map_zero f

theorem quaternionicCompactProductMatrix_symplectic {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : B →ₐ[ℂ] S) :
    (quaternionicCompactProductMatrix p q).map f ∈ Matrix.symplecticGroup (Fin p ⊕ Fin q) S := by
  let E := quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
  let f₁ := f.comp (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
    (quaternionicCompactCoordinateAlgebra q)).toAlgHom
  let f₂ := f.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
    (quaternionicCompactCoordinateAlgebra q)).toAlgHom
  have hp := SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic p) f₁
  have hq := SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic q) f₂
  rw [toSymplecticBlocks_map] at hp hq
  have hT : E ((quaternionicCompactProductMatrix p q).map f) = Matrix.fromBlocks
      (toSymplecticBlocks p S ((quaternionicCompactUniversal p).val.map f₁)) 0 0
      (toSymplecticBlocks q S ((quaternionicCompactUniversal q).val.map f₂)) := by
    convert quaternionicCompactProductMatrix_blocks p q f.toLinearMap using 1 <;> rfl
  apply SymplecticGroup.mem_iff'.mpr
  apply E.injective
  have ht (X : Matrix Idx Idx S) : E X.transpose = (E X).transpose := rfl
  rw [map_mul, map_mul, ht, hT]
  dsimp only [E]
  simp only [quaternionicCompactBlockCoordinatesRing_J,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    SymplecticGroup.mem_iff'.mp hp, SymplecticGroup.mem_iff'.mp hq]

end ClassicalFPP.SectionFive
