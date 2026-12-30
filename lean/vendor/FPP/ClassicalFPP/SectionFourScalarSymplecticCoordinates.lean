import ClassicalFPP.SectionFourSymplecticCompactGroup

/-! The symplectic change of coordinates over an arbitrary complex
algebra, for the universal compact coordinate comparison. -/

noncomputable section
open Matrix

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I S : Type*} [Fintype I] [LinearOrder I] [CommRing S] [Algebra ℂ S]
local notation "N" => Matrix (I ⊕ I) (I ⊕ I) S

def scalarSymplecticCayleyMatrix (I S : Type*) [Fintype I] [LinearOrder I]
    [CommRing S] [Algebra ℂ S] : Matrix (I ⊕ I) (I ⊕ I) S :=
  (symplecticCayleyMatrix I).map (algebraMap ℂ S)

def scalarSymplecticCayleyInverse (I S : Type*) [Fintype I] [LinearOrder I]
    [CommRing S] [Algebra ℂ S] : Matrix (I ⊕ I) (I ⊕ I) S :=
  (symplecticCayleyInverse I).map (algebraMap ℂ S)

def scalarSymplecticBlockGrading (I S : Type*) [Fintype I] [LinearOrder I]
    [CommRing S] [Algebra ℂ S] : Matrix (I ⊕ I) (I ⊕ I) S :=
  (symplecticBlockGrading I).map (algebraMap ℂ S)

theorem scalarSymplecticCayley_mul_inverse :
    scalarSymplecticCayleyMatrix I S * scalarSymplecticCayleyInverse I S = 1 := by
  have h1 : (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).map (algebraMap ℂ S) = 1 :=
    Matrix.map_one _ (map_zero (algebraMap ℂ S)) (map_one (algebraMap ℂ S))
  simpa only [Matrix.map_mul, h1, scalarSymplecticCayleyMatrix,
    scalarSymplecticCayleyInverse] using congrArg
      (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ ↦ M.map (algebraMap ℂ S))
      symplecticCayley_mul_inverse

theorem scalarSymplecticCayley_inverse_mul :
    scalarSymplecticCayleyInverse I S * scalarSymplecticCayleyMatrix I S = 1 := by
  have h1 : (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).map (algebraMap ℂ S) = 1 :=
    Matrix.map_one _ (map_zero (algebraMap ℂ S)) (map_one (algebraMap ℂ S))
  simpa only [Matrix.map_mul, h1, scalarSymplecticCayleyMatrix,
    scalarSymplecticCayleyInverse] using congrArg
      (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ ↦ M.map (algebraMap ℂ S))
      symplecticCayley_inverse_mul

/-- Conjugation by the proved symplectic matrices after scalar extension. -/
def scalarSymplecticCayley : N ≃ₐ[S] N where
  toFun X := scalarSymplecticCayleyInverse I S * X * scalarSymplecticCayleyMatrix I S
  invFun X := scalarSymplecticCayleyMatrix I S * X * scalarSymplecticCayleyInverse I S
  left_inv X := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (scalarSymplecticCayleyMatrix I S)
      (scalarSymplecticCayleyInverse I S), scalarSymplecticCayley_mul_inverse,
      scalarSymplecticCayley_inverse_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (scalarSymplecticCayleyInverse I S)
      (scalarSymplecticCayleyMatrix I S), scalarSymplecticCayley_inverse_mul,
      scalarSymplecticCayley_mul_inverse, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (scalarSymplecticCayleyMatrix I S)
      (scalarSymplecticCayleyInverse I S), scalarSymplecticCayley_mul_inverse, Matrix.one_mul]
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' s := by
    change scalarSymplecticCayleyInverse I S * algebraMap S N s *
      scalarSymplecticCayleyMatrix I S = algebraMap S N s
    rw [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, scalarSymplecticCayley_inverse_mul]

theorem scalarSymplecticCayley_apply (X : N) :
    scalarSymplecticCayley X =
      scalarSymplecticCayleyInverse I S * X * scalarSymplecticCayleyMatrix I S := rfl

theorem scalarSymplecticBlockGrading_eq :
    scalarSymplecticBlockGrading I S = Matrix.fromBlocks 1 0 0 (-1) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;>
    simp [scalarSymplecticBlockGrading, symplecticBlockGrading,
      Matrix.fromBlocks, Matrix.one_apply, hij]

theorem scalarSymplecticCayley_J :
    scalarSymplecticCayley (Matrix.J I S) = Complex.I • scalarSymplecticBlockGrading I S := by
  have h := congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ ↦
    M.map (algebraMap ℂ S)) (symplecticCayley_diagonalizes_J (I := I))
  have hi : (Complex.I • symplecticBlockGrading I).map (algebraMap ℂ S) =
      Complex.I • (symplecticBlockGrading I).map (algebraMap ℂ S) := by
    ext i j
    change (algebraMap ℂ S) (Complex.I * symplecticBlockGrading I i j) =
      Complex.I • (algebraMap ℂ S) (symplecticBlockGrading I i j)
    rw [map_mul, Algebra.smul_def]
  simpa only [Matrix.map_mul, Matrix.map_J, hi,
    scalarSymplecticCayley_apply, scalarSymplecticCayleyMatrix,
    scalarSymplecticCayleyInverse, scalarSymplecticBlockGrading] using h

theorem scalarSymplectic_compact_commutes_J (X : N)
    (hJ : X.transpose * Matrix.J I S * X = Matrix.J I S)
    (hO : X.transpose * X = 1) : X * Matrix.J I S = Matrix.J I S * X := by
  have hsp := SymplecticGroup.mem_iff.mp (SymplecticGroup.mem_iff'.mpr hJ)
  have h := congrArg (fun Y : N ↦ Y * X) hsp
  simpa only [Matrix.mul_assoc, hO, Matrix.mul_one] using h

theorem scalarSymplecticCayley_offDiagonal (X : N)
    (hX : X * Matrix.J I S = Matrix.J I S * X) :
    (scalarSymplecticCayley X).toBlocks₁₂ = 0 ∧
      (scalarSymplecticCayley X).toBlocks₂₁ = 0 := by
  have h := congrArg (scalarSymplecticCayley (I := I) (S := S)) hX
  rw [map_mul, map_mul, scalarSymplecticCayley_J] at h
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  have hc := smul_right_injective (M := N) Complex.I_ne_zero h
  rw [scalarSymplecticBlockGrading_eq] at hc
  rw [← Matrix.fromBlocks_toBlocks (scalarSymplecticCayley X)] at hc
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
    zero_add, add_zero, Matrix.fromBlocks_inj] at hc
  have hz (B : Matrix I I S) (hB : -B = B) : B = 0 := by
    have h2 : (2 : ℂ) • B = 0 := by
      calc
        (2 : ℂ) • B = B + B := two_smul ℂ B
        _ = -B + B := congrArg (fun Y ↦ Y + B) hB.symm
        _ = 0 := neg_add_cancel B
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨hz _ hc.2.1, hz _ hc.2.2.1.symm⟩

theorem scalarSymplecticCayley_symplectic (X : N)
    (hX : X ∈ Matrix.symplecticGroup I S) :
    scalarSymplecticCayley X ∈ Matrix.symplecticGroup I S := by
  let l : Matrix.symplecticGroup I S :=
    ⟨scalarSymplecticCayleyMatrix I S,
      SymplecticGroup.map_mem (symplecticCayleyElement (I := I)).property (algebraMap ℂ S)⟩
  have hli : (l⁻¹).val = scalarSymplecticCayleyInverse I S := by
    rw [SymplecticGroup.coe_inv']
    exact Matrix.inv_eq_left_inv scalarSymplecticCayley_inverse_mul
  have h := (l⁻¹ * (⟨X, hX⟩ : Matrix.symplecticGroup I S) * l).property
  change (l⁻¹).val * X * scalarSymplecticCayleyMatrix I S ∈ Matrix.symplecticGroup I S at h
  rw [hli] at h
  exact h

end ClassicalFPP.SectionFour
