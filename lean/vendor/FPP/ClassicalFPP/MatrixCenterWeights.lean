import ClassicalFPP.SectionFourMatrixOpposite

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ

/-- The standard ascending diagonal element, positive on the lower roots. -/
def matrixAscending : matrixDiagonalLie n :=
  matrixDiagonalParameter n (fun i ↦ (i.val : ℂ))

theorem matrixAscending_pos (p : MatrixLowerIndex n) :
    0 < (matrixLowerWeight n p (matrixAscending n)).re := by
  change 0 < ((Matrix.diagonal (fun i : Fin n ↦ (i.val : ℂ)) p.val.1 p.val.1 -
    Matrix.diagonal (fun i : Fin n ↦ (i.val : ℂ)) p.val.2 p.val.2) : ℂ).re
  rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq, Complex.sub_re,
    Complex.natCast_re,Complex.natCast_re,sub_pos]
  exact_mod_cast (show p.val.2.val < p.val.1.val from p.property)

/-- In the upper triangular Lie algebra every weight of the ascending
diagonal is nonpositive, and its zero space is the diagonal algebra. -/
def upperEigenvectors : Set (matrixUpperLie n) :=
  {X | ∃ a : ℂ, a.re ≤ 0 ∧ (a.re = 0 → X.val ∈ matrixDiagonalLie n) ∧
    ⁅(matrixAscending n : M), X.val⁆ = a • X.val}

theorem upperEigenvectors_span :
    ⊤ ≤ Submodule.span ℂ (upperEigenvectors n) := by
  let d := LieSubalgebra.inclusion (matrixDiagonal_le_upper n)
  let u := LieSubalgebra.inclusion (matrixUpperStrict_le_upper n)
  let W := Submodule.span ℂ (upperEigenvectors n)
  have hd (X : matrixDiagonalLie n) : d X ∈ W := by
    apply Submodule.subset_span
    refine ⟨0,by simp,fun _ ↦ X.property,?_⟩
    rw [zero_smul]
    exact matrix_lie_eq_zero_of_isDiag (matrixAscending n).property X.property
  have hu : ⊤ ≤ W.comap u.toLinearMap := by
    rw [← (matrixUpperStrictBasis n).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,rfl⟩
    change u (matrixUpperStrictBasis n p) ∈ W
    apply Submodule.subset_span
    have h : (-matrixLowerWeight n p (matrixAscending n)).re < 0 := by
      rw [Complex.neg_re,neg_neg_iff_pos]
      exact matrixAscending_pos n p
    exact ⟨_,h.le,fun he ↦ (h.ne he).elim,matrixUpperStrictBasis_weight n p (matrixAscending n)⟩
  intro X _
  obtain ⟨D,E,he⟩ := matrixUpper_decompose n X
  have hx : X = d D + u E := Subtype.ext he
  rw [hx]
  exact W.add_mem (hd D) (hu (show E ∈ (⊤ : Submodule ℂ (matrixUpperStrictLie n)) from trivial))

end ClassicalFPP.SectionFour
