import ClassicalFPP.SectionFourCompactFactorHopf

noncomputable section
open Matrix TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I S : Type*} [Fintype I] [DecidableEq I] [CommRing S]

def compactContragredientUnit (U : Matrix.GeneralLinearGroup I S) : Matrix.GeneralLinearGroup I S where
  val := (U⁻¹).val.transpose
  inv := U.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, U.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, U.inv_mul, Matrix.transpose_one]

theorem compactContragredientUnit_one :
    compactContragredientUnit (1 : Matrix.GeneralLinearGroup I S) = 1 := by
  apply Units.ext
  change (1 : Matrix I I S).transpose = 1
  exact Matrix.transpose_one

theorem compactContragredientUnit_mul (U V : Matrix.GeneralLinearGroup I S) :
    compactContragredientUnit (U * V) = compactContragredientUnit U * compactContragredientUnit V := by
  apply Units.ext
  change ((U * V)⁻¹).val.transpose = (U⁻¹).val.transpose * (V⁻¹).val.transpose
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem compactContragredientUnit_involutive (U : Matrix.GeneralLinearGroup I S) :
    compactContragredientUnit (compactContragredientUnit U) = U := by
  apply Units.ext
  rfl

theorem compactContragredientUnit_map {T : Type*} [CommRing T] (f : S →+* T)
    (U : Matrix.GeneralLinearGroup I S) :
    compactContragredientUnit (Matrix.GeneralLinearGroup.map f U) =
      Matrix.GeneralLinearGroup.map f (compactContragredientUnit U) := by
  apply Units.ext
  rfl

def compactContragredientEquiv : Matrix.GeneralLinearGroup I S ≃* Matrix.GeneralLinearGroup I S where
  toFun := compactContragredientUnit
  invFun := compactContragredientUnit
  left_inv := compactContragredientUnit_involutive
  right_inv := compactContragredientUnit_involutive
  map_mul' := compactContragredientUnit_mul

variable (n : ℕ)
local notation "O" => coordinateHopfAlgebra ℂ n
local notation "U" => generalLinearUniversalUnit n

def generalLinearContragredientCoordinateHom : O →ₐ[ℂ] O :=
  (generalLinearToPoint (R := ℂ) n (compactContragredientUnit U)).ofConv

theorem generalLinearContragredientCoordinateHom_matrix :
    (genericMatrix ℂ n).map (generalLinearContragredientCoordinateHom n) =
      (compactContragredientUnit U).val := by
  ext i j
  simp only [Matrix.map_apply, genericMatrix_apply, generalLinearContragredientCoordinateHom,
    generalLinearToPoint_apply]

private theorem generalLinearContragredientCoordinateHom_unit :
    Matrix.GeneralLinearGroup.map (generalLinearContragredientCoordinateHom n).toRingHom U =
      compactContragredientUnit U := by
  apply Units.ext
  exact generalLinearContragredientCoordinateHom_matrix n

theorem generalLinearContragredientCoordinateHom_square :
    (generalLinearContragredientCoordinateHom n).comp (generalLinearContragredientCoordinateHom n) =
      AlgHom.id ℂ O := by
  let f := (generalLinearContragredientCoordinateHom n).toRingHom
  have hu : Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map f U) = U := by
    rw [generalLinearContragredientCoordinateHom_unit,
      ← compactContragredientUnit_map, generalLinearContragredientCoordinateHom_unit,
      compactContragredientUnit_involutive]
  apply coordinateHopfAlgebra_algHom_ext ℂ n
  intro i j
  rw [← genericMatrix_apply]
  exact congrArg (fun V : Matrix.GeneralLinearGroup (Fin n) O ↦ V.val i j) hu

def generalLinearContragredientCoordinateEquiv : O ≃ₐ[ℂ] O :=
  AlgEquiv.ofAlgHom (generalLinearContragredientCoordinateHom n) (generalLinearContragredientCoordinateHom n)
    (generalLinearContragredientCoordinateHom_square n) (generalLinearContragredientCoordinateHom_square n)

private theorem generalLinearContragredientUniversal_counit :
    (compactContragredientUnit U).val.map (Bialgebra.counitAlgHom ℂ O) = 1 := by
  let ε := Bialgebra.counitAlgHom ℂ O
  have hu : Matrix.GeneralLinearGroup.map ε.toRingHom U = 1 := by
    apply Units.ext
    exact map_counit_genericMatrix ℂ n
  have h := congrArg (fun V : Matrix.GeneralLinearGroup (Fin n) ℂ ↦ V.val)
    (compactContragredientUnit_map ε.toRingHom U).symm
  rw [hu, compactContragredientUnit_one] at h
  exact h

private theorem generalLinearContragredientUniversal_comul :
    (compactContragredientUnit U).val.map (Bialgebra.comulAlgHom ℂ O) =
      (compactContragredientUnit U).val.map (Algebra.TensorProduct.includeLeft : O →ₐ[ℂ] O ⊗[ℂ] O) *
        (compactContragredientUnit U).val.map (Algebra.TensorProduct.includeRight : O →ₐ[ℂ] O ⊗[ℂ] O) := by
  let Δ := Bialgebra.comulAlgHom ℂ O
  let l : O →ₐ[ℂ] O ⊗[ℂ] O := Algebra.TensorProduct.includeLeft
  let r : O →ₐ[ℂ] O ⊗[ℂ] O := Algebra.TensorProduct.includeRight
  have hu : Matrix.GeneralLinearGroup.map Δ.toRingHom U =
      Matrix.GeneralLinearGroup.map l.toRingHom U * Matrix.GeneralLinearGroup.map r.toRingHom U := by
    apply Units.ext
    exact map_comul_genericMatrix ℂ n
  have h := congrArg compactContragredientUnit hu
  rw [compactContragredientUnit_mul, compactContragredientUnit_map Δ.toRingHom,
    compactContragredientUnit_map l.toRingHom, compactContragredientUnit_map r.toRingHom] at h
  exact congrArg (fun V : Matrix.GeneralLinearGroup (Fin n) (O ⊗[ℂ] O) ↦ V.val) h

/-- Inverse transpose is an algebraic group automorphism, with the full
coordinate Hopf algebra and its inverse determinant retained. -/
def generalLinearContragredientHopfEquiv : O ≃ₐc[ℂ] O :=
  BialgEquiv.ofAlgEquiv (generalLinearContragredientCoordinateEquiv n)
    (compactFactor_coordinate_counit n (generalLinearContragredientCoordinateHom n)
      (compactContragredientUnit U).val (generalLinearContragredientCoordinateHom_matrix n)
      (generalLinearContragredientUniversal_counit n))
    (compactFactor_coordinate_comul n (generalLinearContragredientCoordinateHom n)
      (compactContragredientUnit U).val (generalLinearContragredientCoordinateHom_matrix n)
      (generalLinearContragredientUniversal_comul n))

theorem generalLinearContragredientHopfEquiv_involutive (x : O) :
    generalLinearContragredientHopfEquiv n (generalLinearContragredientHopfEquiv n x) = x :=
  AlgHom.congr_fun (generalLinearContragredientCoordinateHom_square n) x

end ClassicalFPP.SectionFour
