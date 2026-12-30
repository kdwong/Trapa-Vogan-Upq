import ClassicalFPP.SectionFourScalarCompactInverse

noncomputable section
open Matrix

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I S : Type*} [Fintype I] [LinearOrder I] [CommRing S] [Algebra ℂ S]
local notation "M" => Matrix I I S
local notation "N" => Matrix (I ⊕ I) (I ⊕ I) S

private theorem scalarCompact_map_scalar_one (a : ℂ) :
    (a • (1 : Matrix I I ℂ)).map (algebraMap ℂ S) = a • (1 : M) := by
  have hs : ∀ z : ℂ, (algebraMap ℂ S) (a • z) = a • (algebraMap ℂ S) z :=
    fun z ↦ (Algebra.ofId ℂ S).toLinearMap.map_smul a z
  rw [Matrix.map_smul _ a hs,
    Matrix.map_one _ (map_zero (algebraMap ℂ S)) (map_one (algebraMap ℂ S))]

theorem scalarSymplecticCayleyMatrix_blocks :
    scalarSymplecticCayleyMatrix I S =
      Matrix.fromBlocks 1 ((-Complex.I / 2) • (1 : M))
        (-Complex.I • (1 : M)) ((1 / 2 : ℂ) • (1 : M)) := by
  simp only [scalarSymplecticCayleyMatrix, symplecticCayleyMatrix,
    Matrix.fromBlocks_map, scalarCompact_map_scalar_one,
    Matrix.map_one _ (map_zero (algebraMap ℂ S)) (map_one (algebraMap ℂ S))]

/-- The change of symplectic coordinates fixes every repeated diagonal
block; no nonvanishing hypothesis on its entries is required. -/
theorem scalarSymplecticCayley_doubled (D : M) :
    scalarSymplecticCayley (Matrix.fromBlocks D 0 0 D) = Matrix.fromBlocks D 0 0 D := by
  have hP : Commute (Matrix.fromBlocks D 0 0 D) (scalarSymplecticCayleyMatrix I S) := by
    rw [scalarSymplecticCayleyMatrix_blocks]
    change _ * _ = _ * _
    simp only [Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add]
  rw [scalarSymplecticCayley_apply, Matrix.mul_assoc, hP.eq,
    ← Matrix.mul_assoc, scalarSymplecticCayley_inverse_mul, Matrix.one_mul]

theorem scalarSymplecticCayley_commute_doubled_iff (X : N) (D : M) :
    Commute (scalarSymplecticCayley X) (Matrix.fromBlocks D 0 0 D) ↔
      Commute X (Matrix.fromBlocks D 0 0 D) := by
  have he := (scalarSymplecticCayley (I := I) (S := S)).injective.eq_iff
    (a := X * Matrix.fromBlocks D 0 0 D) (b := Matrix.fromBlocks D 0 0 D * X)
  change scalarSymplecticCayley X * Matrix.fromBlocks D 0 0 D =
      Matrix.fromBlocks D 0 0 D * scalarSymplecticCayley X ↔
    X * Matrix.fromBlocks D 0 0 D = Matrix.fromBlocks D 0 0 D * X
  simpa only [map_mul, scalarSymplecticCayley_doubled] using he

theorem compactUpperBlock_commute_of_doubled (X : N) (D : M)
    (h : Commute X (Matrix.fromBlocks D 0 0 D)) : Commute X.toBlocks₁₁ D := by
  have he := congrArg (fun Y : N ↦ Y.toBlocks₁₁) h.eq
  rw [← Matrix.fromBlocks_toBlocks X] at he
  change X.toBlocks₁₁ * D = D * X.toBlocks₁₁
  simpa only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] using he

end ClassicalFPP.SectionFour
