import ClassicalFPP.DiagonalLaurentWeights
import ClassicalFPP.SectionFourDefiningComodule
import ClassicalFPP.SectionFourCompactContragredient
import ClassicalFPP.SectionFourCompactPointSeparation
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate

/-! The diagonal torus of the original compact group in the native
highest-weight phase. -/

noncomputable section

open Matrix Module TauCeti.Comodule TauCeti.GeneralLinear
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
local notation "I" => Fin n
local notation "T" => DiagonalLaurentCoordinate I
local notation "Coord" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "G" => coordinateHopfAlgebra ℂ n

/-- The defining matrix over the Laurent algebra of the diagonal torus. -/
def diagonalLaurentMatrix : Matrix I I T :=
  Matrix.diagonal fun i ↦ diagonalLaurentMonomial (Pi.single i 1)

private theorem diagonalLaurentMatrix_comul (i j : I) :
    Coalgebra.comul (R := ℂ) (diagonalLaurentMatrix n i j) =
      ∑ k, diagonalLaurentMatrix n i k ⊗ₜ[ℂ] diagonalLaurentMatrix n k j := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simpa only [diagonalLaurentMatrix, Matrix.diagonal_apply_eq] using
        (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ)
          (Pi.single i 1 : I → ℤ)).comul_eq_tmul_self
    · simp [diagonalLaurentMatrix, Matrix.diagonal_apply_ne _ h]
  · intro k _ hk
    simp only [diagonalLaurentMatrix, Matrix.diagonal_apply_ne _ (Ne.symm hk), TensorProduct.zero_tmul]
  · simp

private theorem diagonalLaurentMatrix_counit (i j : I) :
    Coalgebra.counit (R := ℂ) (diagonalLaurentMatrix n i j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simpa only [diagonalLaurentMatrix, Matrix.diagonal_apply_eq, if_pos rfl, ite_true] using
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ)
        (Pi.single i 1 : I → ℤ)).counit_eq_one
  · simp [diagonalLaurentMatrix, h]

private abbrev diagonalLaurentDefining : TauCeti.Comodule ℂ T (I → ℂ) :=
  definingMatrixComodule (diagonalLaurentMatrix n)
    (diagonalLaurentMatrix_comul n) (diagonalLaurentMatrix_counit n)

/-- Restriction of general linear coordinates to the diagonal torus. -/
def diagonalLaurentGLCoordinate : G →ₐc[ℂ] T :=
  letI := diagonalLaurentDefining n
  coordinateBialgHom (H := T) (Pi.basisFun ℂ I)

theorem diagonalLaurentGLCoordinate_matrix :
    (genericMatrix ℂ n).map (diagonalLaurentGLCoordinate n) = diagonalLaurentMatrix n := by
  let _ := diagonalLaurentDefining n
  have ht : (genericMatrix ℂ n).map (diagonalLaurentGLCoordinate n) =
      coefficientMatrix (C := T) (Pi.basisFun ℂ I) := by
    apply Matrix.ext
    intro i j
    change coordinateBialgHom (H := T) (Pi.basisFun ℂ I) (genericMatrix ℂ n i j) = _
    rw [genericMatrix_apply, coordinateBialgHom_X]
  exact ht.trans (definingMatrixComodule_coefficients (diagonalLaurentMatrix n)
    (diagonalLaurentMatrix_comul n) (diagonalLaurentMatrix_counit n))

/-- The full compact coordinate equivalence in the native, inverse
transpose phase. -/
def lemma47NativeCompactHopfEquiv : G ≃ₐc[ℂ] Coord :=
  (generalLinearContragredientHopfEquiv n).trans (compactGeneralLinearHopfEquiv n)

/-- The restriction to the diagonal torus in native compact coordinates. -/
def lemma47NativeDiagonalCoordinate : Coord →ₐc[ℂ] T :=
  (diagonalLaurentGLCoordinate n).comp (lemma47NativeCompactHopfEquiv n).symm.toBialgHom

theorem lemma47NativeDiagonalCoordinate_apply (x : G) :
    lemma47NativeDiagonalCoordinate n (lemma47NativeCompactHopfEquiv n x) = diagonalLaurentGLCoordinate n x := by
  change diagonalLaurentGLCoordinate n
    ((lemma47NativeCompactHopfEquiv n).symm (lemma47NativeCompactHopfEquiv n x)) = _
  rw [BialgEquiv.symm_apply_apply]

private def diagonalLaurentCharacter (z : I → ℂˣ) : Multiplicative (I → ℤ) →* ℂ where
  toFun β := ∏ i, (((z i) ^ β.toAdd i : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' a b := by
    change (∏ i, (((z i) ^ (a.toAdd i + b.toAdd i) : ℂˣ) : ℂ)) = _
    simp only [_root_.zpow_add, Units.val_mul, Finset.prod_mul_distrib]

/-- Evaluation of Laurent characters at the indicated diagonal group point. -/
def diagonalLaurentEvaluation (z : I → ℂˣ) : T →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (I → ℤ) (diagonalLaurentCharacter n z)

theorem diagonalLaurentEvaluation_monomial (z : I → ℂˣ) (β : I → ℤ) :
    diagonalLaurentEvaluation n z (diagonalLaurentMonomial β) = ∏ i, (((z i) ^ β i : ℂˣ) : ℂ) := by
  simp [diagonalLaurentEvaluation, diagonalLaurentCharacter, AddMonoidAlgebra.lift_single]

/-- The points supported on one diagonal coordinate distinguish any
two different Laurent monomials. -/
theorem diagonalLaurentEvaluation_separates_monomials (α β : I → ℤ) (hne : α ≠ β) :
    ∃ z : I → ℂˣ, diagonalLaurentEvaluation n z (diagonalLaurentMonomial α) ≠
      diagonalLaurentEvaluation n z (diagonalLaurentMonomial β) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let a : ℂˣ := Units.mk0 2 (by norm_num)
  let z : I → ℂˣ := Function.update (fun _ ↦ 1) i a
  refine ⟨z, fun h ↦ hi ?_⟩
  have he (γ : I → ℤ) : diagonalLaurentEvaluation n z (diagonalLaurentMonomial γ) = (2 : ℂ) ^ γ i := by
    rw [diagonalLaurentEvaluation_monomial, Finset.prod_eq_single i]
    · simp only [z, Function.update_self, Units.val_zpow_eq_zpow_val]
      rfl
    · intro l _ hl
      simp [z, Function.update_of_ne hl]
    · simp
  rw [he, he] at h
  apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h

theorem diagonalLaurentEvaluation_matrix (z : I → ℂˣ) :
    (diagonalLaurentMatrix n).map (diagonalLaurentEvaluation n z) = Matrix.diagonal fun i ↦ (z i : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.map_apply, diagonalLaurentMatrix, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      diagonalLaurentEvaluation_monomial, Finset.prod_eq_single i]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  · simp [diagonalLaurentMatrix, Matrix.diagonal_apply_ne _ h]

/-- The original compact point whose native matrix has diagonal $z$. -/
def lemma47NativeDiagonalPoint (z : I → ℂˣ) : Coord →ₐ[ℂ] ℂ :=
  (diagonalLaurentEvaluation n z).comp (lemma47NativeDiagonalCoordinate n).toAlgHom

theorem lemma47NativeDiagonalPoint_matrix (z : I → ℂˣ) :
    ((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map (lemma47NativeDiagonalPoint n z) =
      Matrix.diagonal fun i ↦ (z i : ℂ) := by
  have h : ((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map (lemma47NativeDiagonalCoordinate n) =
      (genericMatrix ℂ n).map (diagonalLaurentGLCoordinate n) :=
    Matrix.ext fun i j ↦ lemma47NativeDiagonalCoordinate_apply n (genericMatrix ℂ n i j)
  change ((((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map (lemma47NativeDiagonalCoordinate n)).map
    (diagonalLaurentEvaluation n z)) = _
  rw [h, diagonalLaurentGLCoordinate_matrix, diagonalLaurentEvaluation_matrix]

end ClassicalFPP.SectionFour
