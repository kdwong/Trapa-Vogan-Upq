import ClassicalFPP.GoodRangeUnitaryReflection

noncomputable section
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  {X : Representations P} {γ : PairConjugation P}

/-- Real rescaling preserves the invariant Hermitian form. -/
def pairFormRealScale (H : X.InvariantHermitianForm γ) (r : ℝ) :
    X.InvariantHermitianForm γ where
  toForm := (r : ℂ) • H.toForm
  hermitian := ⟨fun v w ↦ by
    change star ((r : ℂ) * H.toForm v w) = (r : ℂ) * H.toForm w v
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, H.hermitian.eq]
    exact mul_comm _ _⟩
  lieInvariant := by
    intro z v w
    change (r : ℂ) * H.toForm (X.action z v) w = _
    rw [H.lieInvariant]
    rfl
  compactInvariant := by
    intro p v w
    change (r : ℂ) * H.toForm _ _ = _
    rw [H.compactInvariant]
    rfl

@[simp] theorem pairFormRealScale_apply (H : X.InvariantHermitianForm γ)
    (r : ℝ) (v w : X.V) :
    (pairFormRealScale H r).toForm v w = (r : ℂ) * H.toForm v w := rfl

theorem pairFormRealScale_ne_zero (H : X.InvariantHermitianForm γ)
    {r : ℝ} (hr : r ≠ 0) (hH : H.toForm ≠ 0) :
    (pairFormRealScale H r).toForm ≠ 0 :=
  smul_ne_zero (by exact_mod_cast hr) hH

theorem pairFormRealScale_nondegenerate (H : X.InvariantHermitianForm γ)
    {r : ℝ} (hr : r ≠ 0) (hH : H.toForm.Nondegenerate) :
    (pairFormRealScale H r).toForm.Nondegenerate := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  constructor
  · intro v hv
    exact hH.1 v fun w ↦ (mul_eq_zero.mp (hv w)).resolve_left hr'
  · intro v hv
    exact hH.2 v fun w ↦ (mul_eq_zero.mp (hv w)).resolve_left hr'

end ClassicalFPP.SectionFour
