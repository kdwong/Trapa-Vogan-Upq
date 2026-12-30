import ClassicalFPP.SectionFourCompactLeviLevelPolynomial

noncomputable section
open Matrix
open scoped TensorProduct Classical

set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem determinant_eval_isUnit {I P S : Type*} [Fintype I] [DecidableEq I]
    [CommRing P] [Algebra ℂ P] [CommRing S] [Algebra ℂ S]
    (f : P →ₐ[ℂ] S) (G : Matrix I I P) (U : Matrix.GeneralLinearGroup I S)
    (h : G.map f = U.val) : IsUnit (f G.det) := by
  have he : f G.det = U.val.det :=
    (AlgHom.map_det f G).trans (congrArg (fun M : Matrix I I S ↦ M.det) h)
  exact he.symm ▸ U.isUnit.map Matrix.detMonoidHom

theorem coordinate_inverse_comp_of_matrix {I B C : Type*}
    [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (X : Matrix I I B) (Y : Matrix I I C) (f : B →ₐ[ℂ] C) (g : C →ₐ[ℂ] B)
    (hext : ∀ (a b : B →ₐ[ℂ] B), X.map a = X.map b → a = b)
    (hf : X.map f = Y) (hg : Y.map g = X) :
    g.comp f = AlgHom.id ℂ B := by
  apply hext
  change (X.map f).map g = X
  exact (congrArg (fun M : Matrix I I C ↦ M.map g) hf).trans hg

variable (n : ℕ) (c : Fin n → ℝ)
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "P" => CompactLeviLevelPolynomial n c
local notation "C" => CompactLeviLevelCoordinateAlgebra n c
local notation "U" => compactLeviUniversalGeneralLinear n c

def compactLeviLevelCoefficientEval : P →ₐ[ℂ] B :=
  MvPolynomial.aeval
    (fun p : CompactLeviLevelEntry n c ↦ (U).val p.1.1 p.1.2)

theorem compactLeviLevelCoefficientEval_matrix :
    (compactLeviLevelGenericMatrix n c).map (compactLeviLevelCoefficientEval n c) =
      (U).val := by
  ext i j
  by_cases hij : c i = c j
  · simp only [Matrix.map_apply, compactLeviLevelGenericMatrix, dif_pos hij,
      compactLeviLevelCoefficientEval, MvPolynomial.aeval_X]
  · rw [Matrix.map_apply, compactLeviLevelGenericMatrix_off_level n c i j hij, map_zero]
    exact ((matrix_commute_real_diagonal_iff (U).val c).mp
      (compactLeviUniversalGeneralLinear_commute_diagonal n c) i j hij).symm

theorem compactLeviLevelCoefficientEval_determinant_unit :
    IsUnit (compactLeviLevelCoefficientEval n c (compactLeviLevelGenericMatrix n c).det) :=
  determinant_eval_isUnit (compactLeviLevelCoefficientEval n c)
    (compactLeviLevelGenericMatrix n c) (U) (compactLeviLevelCoefficientEval_matrix n c)

/-- Evaluation of every original allowed coefficient and of the full
determinant inverse in the actual compact Levi coordinate algebra. -/
def compactLeviLevelReverse : C →ₐ[ℂ] B :=
  IsLocalization.Away.liftAlgHom (compactLeviLevelGenericMatrix n c).det
    (compactLeviLevelCoefficientEval_determinant_unit n c)

theorem compactLeviLevelReverse_polynomial (x : P) :
    compactLeviLevelReverse n c (compactLeviLevelPolynomialMap n c x) =
      compactLeviLevelCoefficientEval n c x := by
  change IsLocalization.Away.lift (compactLeviLevelGenericMatrix n c).det
    (compactLeviLevelCoefficientEval_determinant_unit n c)
    (algebraMap P C x) = _
  exact IsLocalization.Away.lift_eq _ _ _

theorem compactLeviLevelReverse_matrix :
    (compactLeviLevelUniversal n c).val.map (compactLeviLevelReverse n c) = (U).val := by
  ext i j
  change compactLeviLevelReverse n c
      (compactLeviLevelPolynomialMap n c (compactLeviLevelGenericMatrix n c i j)) =
    (U).val i j
  exact (compactLeviLevelReverse_polynomial n c (compactLeviLevelGenericMatrix n c i j)).trans
    (congrArg (fun M : Matrix (Fin n) (Fin n) B ↦ M i j)
      (compactLeviLevelCoefficientEval_matrix n c))

/-- The original compact Levi evaluated on the full universal matrix
preserving its signed levels. -/
def compactLeviLevelForward : B →ₐ[ℂ] C :=
  compactLeviComplexCoordinateEval n c (compactLeviLevelUniversal n c)
    (compactLeviLevelUniversal_commute n c)

theorem compactLeviLevelForward_matrix :
    (U).val.map (compactLeviLevelForward n c) = (compactLeviLevelUniversal n c).val :=
  compactLeviComplexCoordinateEval_upperBlock n c (compactLeviLevelUniversal n c)
    (compactLeviLevelUniversal_commute n c)

theorem compactLeviLevelReverse_comp_forward :
    (compactLeviLevelReverse n c).comp (compactLeviLevelForward n c) = AlgHom.id ℂ B :=
  coordinate_inverse_comp_of_matrix (U).val (compactLeviLevelUniversal n c).val
    (compactLeviLevelForward n c) (compactLeviLevelReverse n c)
    (fun a b h ↦ compactLeviBlockCoordinate_ext n c B h)
    (compactLeviLevelForward_matrix n c) (compactLeviLevelReverse_matrix n c)

theorem compactLeviLevelForward_comp_reverse :
    (compactLeviLevelForward n c).comp (compactLeviLevelReverse n c) = AlgHom.id ℂ C := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (compactLeviLevelGenericMatrix n c).det)
  apply MvPolynomial.algHom_ext
  intro p
  change compactLeviLevelForward n c
      (compactLeviLevelReverse n c
        (compactLeviLevelPolynomialMap n c (MvPolynomial.X p))) =
    compactLeviLevelPolynomialMap n c (MvPolynomial.X p)
  rw [compactLeviLevelReverse_polynomial]
  rw [compactLeviLevelCoefficientEval, MvPolynomial.aeval_X]
  have hp := congrArg (fun M : Matrix (Fin n) (Fin n) C ↦ M p.1.1 p.1.2)
    (compactLeviLevelForward_matrix n c)
  change compactLeviLevelForward n c ((U).val p.1.1 p.1.2) =
    compactLeviLevelPolynomialMap n c (MvPolynomial.X p)
  simpa only [compactLeviLevelUniversal_matrix, Matrix.map_apply,
    compactLeviLevelGenericMatrix, dif_pos p.property] using hp

/-- The full original compact Levi coordinate algebra is the determinant
localization of the polynomial algebra in all entries within equal
signed-content levels. No regularity or nonzero-content hypothesis is used. -/
def compactLeviLevelCoordinateEquiv : B ≃ₐ[ℂ] C :=
  AlgEquiv.ofAlgHom (compactLeviLevelForward n c) (compactLeviLevelReverse n c)
    (compactLeviLevelForward_comp_reverse n c) (compactLeviLevelReverse_comp_forward n c)

theorem compactLeviLevelCoordinateEquiv_matrix :
    (U).val.map (compactLeviLevelCoordinateEquiv n c) = (compactLeviLevelUniversal n c).val :=
  compactLeviLevelForward_matrix n c

theorem compactLeviComplexCoordinate_isDomain : IsDomain B :=
  Function.Injective.isDomain (compactLeviLevelCoordinateEquiv n c)
    (compactLeviLevelCoordinateEquiv n c).injective

theorem compactLeviComplexCoordinate_connected (e : B) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  letI := compactLeviComplexCoordinate_isDomain n c
  have hz : e * (e - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  exact (mul_eq_zero.mp hz).imp_right (fun h ↦ sub_eq_zero.mp h)

end ClassicalFPP.SectionFour
