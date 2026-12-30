import ClassicalFPP.SectionFourCompactCoordinateEquivalence
import Mathlib.RingTheory.Bialgebra.Equiv

/-! Compatibility of the compact coordinate isomorphism with the original
comultiplication and counit. -/

noncomputable section
open Matrix TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "O" => coordinateHopfAlgebra ℂ r
local notation "Idx" => Fin r ⊕ Fin r

theorem compactComplexDefiningMatrix_comul_matrix :
    (compactComplexDefiningMatrix r).map (Bialgebra.comulAlgHom ℂ A) =
      (compactComplexDefiningMatrix r).map
          (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A) *
        (compactComplexDefiningMatrix r).map
          (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A) := by
  ext i j
  rw [Matrix.map_apply, Bialgebra.comulAlgHom_apply,
    compactComplexDefiningMatrix_comul, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.map_apply, Matrix.map_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

private theorem compactHopf_upperBlock_mul
    {S : Type*} [CommRing S] (X Y : Matrix Idx Idx S) (hX : X.toBlocks₁₂ = 0) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, hX, Matrix.zero_mul, add_zero]

theorem compactUniversalGeneralLinear_comul_matrix :
    (compactUniversalGeneralLinear r).val.map (Bialgebra.comulAlgHom ℂ A) =
      (compactUniversalGeneralLinear r).val.map
          (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A) *
        (compactUniversalGeneralLinear r).val.map
          (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A) := by
  let L : A →ₐ[ℂ] A ⊗[ℂ] A := Algebra.TensorProduct.includeLeft
  let R : A →ₐ[ℂ] A ⊗[ℂ] A := Algebra.TensorProduct.includeRight
  let Δ : A →ₐ[ℂ] A ⊗[ℂ] A :=
    { toRingHom := (Bialgebra.comulAlgHom ℂ A).toRingHom
      commutes' := by
        intro z
        change Coalgebra.comul (R := ℂ) (algebraMap ℂ A z) =
          algebraMap ℂ (A ⊗[ℂ] A) z
        rw [Algebra.algebraMap_eq_smul_one, map_smul]
        have h1 : Coalgebra.comul (R := ℂ) (1 : A) = 1 :=
          map_one (Bialgebra.comulAlgHom ℂ A)
        rw [h1, Algebra.algebraMap_eq_smul_one] }
  have hc : (compactUniversalCayleyMatrix r).map (Bialgebra.comulAlgHom ℂ A) =
      (compactUniversalCayleyMatrix r).map L * (compactUniversalCayleyMatrix r).map R := by
    change (scalarSymplecticCayley (compactComplexDefiningMatrix r)).map
      Δ = _
    rw [scalarSymplecticCayley_map (I := Fin r) (S := A) (T := A ⊗[ℂ] A) Δ
      (compactComplexDefiningMatrix r), compactComplexDefiningMatrix_comul_matrix,
      map_mul (scalarSymplecticCayley (I := Fin r) (S := A ⊗[ℂ] A))
        ((compactComplexDefiningMatrix r).map L) ((compactComplexDefiningMatrix r).map R),
      ← scalarSymplecticCayley_map (I := Fin r) (S := A) (T := A ⊗[ℂ] A)
        L (compactComplexDefiningMatrix r),
      ← scalarSymplecticCayley_map (I := Fin r) (S := A) (T := A ⊗[ℂ] A)
        R (compactComplexDefiningMatrix r)]
    rfl
  have hL : ((compactUniversalCayleyMatrix r).map L).toBlocks₁₂ = 0 := by
    change ((compactUniversalCayleyMatrix r).toBlocks₁₂).map L = 0
    rw [(compactUniversalCayley_offDiagonal r).1]
    exact Matrix.map_zero _ (map_zero L)
  have hu := congrArg (fun M : Matrix Idx Idx (A ⊗[ℂ] A) ↦ M.toBlocks₁₁) hc
  rw [compactHopf_upperBlock_mul r ((compactUniversalCayleyMatrix r).map L)
    ((compactUniversalCayleyMatrix r).map R) hL] at hu
  exact hu

theorem compactUniversalGeneralLinear_counit_matrix :
    (compactUniversalGeneralLinear r).val.map (Bialgebra.counitAlgHom ℂ A) = 1 := by
  let ε := Bialgebra.counitAlgHom ℂ A
  have hT : (compactComplexDefiningMatrix r).map ε = 1 := by
    ext i j
    exact compactComplexDefiningMatrix_counit r i j
  have hC : (compactUniversalCayleyMatrix r).map ε = 1 := by
    change (scalarSymplecticCayley (compactComplexDefiningMatrix r)).map ε = 1
    rw [scalarSymplecticCayley_map, hT, map_one]
  have hu := congrArg (fun M : Matrix Idx Idx ℂ ↦ M.toBlocks₁₁) hC
  change (compactUniversalGeneralLinear r).val.map ε = (1 : Matrix Idx Idx ℂ).toBlocks₁₁ at hu
  have h1 : (1 : Matrix Idx Idx ℂ).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  exact hu.trans h1

theorem compactGeneralLinearCoordinateHom_counit :
    (Bialgebra.counitAlgHom ℂ A).comp (compactGeneralLinearCoordinateHom r) =
      Bialgebra.counitAlgHom ℂ O := by
  have hm : (genericMatrix ℂ r).map
      ((Bialgebra.counitAlgHom ℂ A).comp (compactGeneralLinearCoordinateHom r)) =
        (genericMatrix ℂ r).map (Bialgebra.counitAlgHom ℂ O) := by
    change ((genericMatrix ℂ r).map (compactGeneralLinearCoordinateHom r)).map
      (Bialgebra.counitAlgHom ℂ A) = _
    rw [compactGeneralLinearCoordinateHom_matrix, compactUniversalGeneralLinear_counit_matrix,
      map_counit_genericMatrix]
  apply coordinateHopfAlgebra_algHom_ext ℂ r
  intro i j
  simpa only [Matrix.map_apply, genericMatrix_apply] using
    congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j) hm

theorem compactGeneralLinearCoordinateHom_comul :
    (Algebra.TensorProduct.map (compactGeneralLinearCoordinateHom r)
        (compactGeneralLinearCoordinateHom r)).comp (Bialgebra.comulAlgHom ℂ O) =
      (Bialgebra.comulAlgHom ℂ A).comp (compactGeneralLinearCoordinateHom r) := by
  let θ := compactGeneralLinearCoordinateHom r
  let F := Algebra.TensorProduct.map θ θ
  have hL : ((genericMatrix ℂ r).map
      (Algebra.TensorProduct.includeLeft : O →ₐ[ℂ] O ⊗[ℂ] O)).map F =
        (compactUniversalGeneralLinear r).val.map
          (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A) := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin r) (Fin r) A ↦ M i j)
      (compactGeneralLinearCoordinateHom_matrix r)
    change θ (genericMatrix ℂ r i j) = (compactUniversalGeneralLinear r).val i j at hij
    change F (genericMatrix ℂ r i j ⊗ₜ[ℂ] (1 : O)) =
      (compactUniversalGeneralLinear r).val i j ⊗ₜ[ℂ] (1 : A)
    rw [Algebra.TensorProduct.map_tmul, map_one, hij]
  have hR : ((genericMatrix ℂ r).map
      (Algebra.TensorProduct.includeRight : O →ₐ[ℂ] O ⊗[ℂ] O)).map F =
        (compactUniversalGeneralLinear r).val.map
          (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A) := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin r) (Fin r) A ↦ M i j)
      (compactGeneralLinearCoordinateHom_matrix r)
    change θ (genericMatrix ℂ r i j) = (compactUniversalGeneralLinear r).val i j at hij
    change F ((1 : O) ⊗ₜ[ℂ] genericMatrix ℂ r i j) =
      (1 : A) ⊗ₜ[ℂ] (compactUniversalGeneralLinear r).val i j
    rw [Algebra.TensorProduct.map_tmul, map_one, hij]
  have hm : (genericMatrix ℂ r).map (F.comp (Bialgebra.comulAlgHom ℂ O)) =
      (genericMatrix ℂ r).map ((Bialgebra.comulAlgHom ℂ A).comp θ) := by
    change ((genericMatrix ℂ r).map (Bialgebra.comulAlgHom ℂ O)).map F =
      ((genericMatrix ℂ r).map θ).map (Bialgebra.comulAlgHom ℂ A)
    rw [map_comul_genericMatrix, Matrix.map_mul, hL, hR,
      compactGeneralLinearCoordinateHom_matrix, compactUniversalGeneralLinear_comul_matrix]
  apply coordinateHopfAlgebra_algHom_ext ℂ r
  intro i j
  simpa only [Matrix.map_apply, genericMatrix_apply] using
    congrArg (fun M : Matrix (Fin r) (Fin r) (A ⊗[ℂ] A) ↦ M i j) hm

/-- The full coordinate isomorphism preserves the original coalgebra structure. -/
def compactGeneralLinearHopfEquiv : O ≃ₐc[ℂ] A :=
  BialgEquiv.ofAlgEquiv (compactGeneralLinearCoordinateEquiv r)
    (compactGeneralLinearCoordinateHom_counit r) (compactGeneralLinearCoordinateHom_comul r)

end ClassicalFPP.SectionFour
