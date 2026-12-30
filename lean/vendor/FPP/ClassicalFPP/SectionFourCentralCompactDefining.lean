import ClassicalFPP.SectionFourCompactContragredient
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.ExteriorTangent

/-! The native defining compact representation used for the central exterior power. -/

noncomputable section
open Matrix TauCeti.GeneralLinear TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
local notation "O" => coordinateHopfAlgebra ℂ n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n

private theorem generic_defining_comul (i j : Fin n) :
    Coalgebra.comul (R := ℂ) (genericMatrix ℂ n i j) =
      ∑ l, genericMatrix ℂ n i l ⊗ₜ[ℂ] genericMatrix ℂ n l j := by
  have h := congrArg (fun M ↦ M i j) (map_comul_genericMatrix ℂ n)
  simpa only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

private theorem generic_defining_counit (i j : Fin n) :
    Coalgebra.counit (R := ℂ) (genericMatrix ℂ n i j) = if i = j then 1 else 0 := by
  have h := congrArg (fun M ↦ M i j) (map_counit_genericMatrix ℂ n)
  simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply] using h

private abbrev genericDefiningComodule : TauCeti.Comodule ℂ O (Fin n → ℂ) :=
  definingMatrixComodule (genericMatrix ℂ n) (generic_defining_comul n) (generic_defining_counit n)

/-- The native compact defining coordinates are the contragredient of
the auxiliary Cayley defining coordinates. -/
def centralNativeCompactCoordinateEquiv : O ≃ₐc[ℂ] A :=
  (generalLinearContragredientHopfEquiv n).trans (compactGeneralLinearHopfEquiv n)

@[implicit_reducible] def centralNativeCompactDefining : RationalRepresentation (compactSymplecticCoordinateAlgebra n)
    (Fin n → ℂ) :=
  letI := genericDefiningComodule n
  Corestrict (M := Fin n → ℂ) (centralNativeCompactCoordinateEquiv n).toCoalgHom

theorem centralNativeCompactCoordinateMatrix :
    (genericMatrix ℂ n).map (centralNativeCompactCoordinateEquiv n) =
      (compactUniversalCayleyMatrix n).toBlocks₂₂ := by
  have hmap : Matrix.GeneralLinearGroup.map (compactGeneralLinearHopfEquiv n).toAlgEquiv.toAlgHom.toRingHom
      (generalLinearUniversalUnit n) = compactUniversalGeneralLinear n := by
    apply Units.ext
    exact compactGeneralLinearCoordinateHom_matrix n
  change ((genericMatrix ℂ n).map (generalLinearContragredientHopfEquiv n)).map
    (compactGeneralLinearHopfEquiv n) = _
  rw [show (genericMatrix ℂ n).map (generalLinearContragredientHopfEquiv n) =
      (compactContragredientUnit (generalLinearUniversalUnit n)).val from
    generalLinearContragredientCoordinateHom_matrix n]
  have h := congrArg (fun U : Matrix.GeneralLinearGroup (Fin n) A ↦ U.val)
    (compactContragredientUnit_map
      (compactGeneralLinearHopfEquiv n).toAlgEquiv.toAlgHom.toRingHom (generalLinearUniversalUnit n))
  rw [hmap] at h
  change (compactContragredientUnit (compactUniversalGeneralLinear n)).val =
    (compactContragredientUnit (generalLinearUniversalUnit n)).val.map
      (compactGeneralLinearHopfEquiv n) at h
  rw [← h, compactUniversalCayley_eq_blocks]
  rfl

theorem centralNativeCompactDefining_component (f : A →ₗ[ℂ] ℂ) (v : Fin n → ℂ) :
    LinearMap.tensorComponent f ((centralNativeCompactDefining n).coact v) =
      ((compactUniversalCayleyMatrix n).toBlocks₂₂.map f).toLin' v := by
  suffices h : (LinearMap.tensorComponent f).comp (centralNativeCompactDefining n).coact =
      ((compactUniversalCayleyMatrix n).toBlocks₂₂.map f).toLin' by
    exact LinearMap.congr_fun h v
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro i
  ext j
  change (LinearMap.tensorComponent f
    (TensorProduct.map LinearMap.id (centralNativeCompactCoordinateEquiv n).toCoalgHom.toLinearMap
      (definingMatrixCoact (genericMatrix ℂ n) (Pi.basisFun ℂ (Fin n) i)))) j = _
  rw [definingMatrixCoact_basis]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.tensorComponent_tmul]
  have hc := congrArg (fun M : Matrix (Fin n) (Fin n) A ↦ M j i)
    (centralNativeCompactCoordinateMatrix n)
  simp only [Matrix.map_apply] at hc
  simp [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec,
    Matrix.map_apply, ← hc, Pi.single_apply, eq_comm]
  rfl

end ClassicalFPP.SectionFour
