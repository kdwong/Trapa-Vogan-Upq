import ClassicalFPP.HermitianRestriction
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.QuadraticForm.Signature

noncomputable section

namespace ClassicalFPP

variable {V V' J J' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
  [Module ℝ J] [IsScalarTower ℝ ℂ J] [Module ℝ J'] [IsScalarTower ℝ ℂ J']

/-- Congruence of normalized forms under a regular sorting equivalence
induces an isometry on the selected quotients and preserves their dimensions
and their positive and negative indices. -/
theorem selected_quotient_indices_of_reordering
    (R : V' ≃ₗ[ℂ] V) (q : V →ₗ[ℂ] J) (q' : V' →ₗ[ℂ] J')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hR : ∀ x y, H' (q' x) (q' y) = H (q (R x)) (q (R y))) :
    let Q := (hermitianRealPart H).toQuadraticMap
    let Q' := (hermitianRealPart H').toQuadraticMap
    ∃ E : J' ≃ₗ[ℂ] J, (∀ x, E (q' x) = q (R x)) ∧
      (∀ x y, H' x y = H (E x) (E y)) ∧ Module.finrank ℂ J' = Module.finrank ℂ J ∧
      sigPos Q' = sigPos Q ∧ sigNeg Q' = sigNeg Q := by
  intro Q Q'
  let A := q.comp R.toLinearMap
  have hA : Function.Surjective A := hq.comp R.surjective
  have h (x y : V') : H' (q' x) (q' y) = H (A x) (A y) := hR x y
  have hk : q'.ker = A.ker := by
    ext x
    change q' x = 0 ↔ A x = 0
    constructor
    · intro hx
      apply hH
      intro y
      obtain ⟨z, rfl⟩ := hA y
      rw [← h, hx, map_zero, LinearMap.zero_apply]
    · intro hx
      apply hH'
      intro y
      obtain ⟨z, rfl⟩ := hq' y
      rw [h, hx, map_zero, LinearMap.zero_apply]
  let E := (q'.quotKerEquivOfSurjective hq').symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (A.quotKerEquivOfSurjective hA))
  have he (x : V') : E (q' x) = A x := by
    simp only [E, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hform (x y : J') : H' x y = H (E x) (E y) := by
    obtain ⟨v, rfl⟩ := hq' x
    obtain ⟨w, rfl⟩ := hq' y
    rw [he, he]
    exact h v w
  have hQ : Q'.Equivalent Q :=
    ⟨⟨E.restrictScalars ℝ, fun x ↦ congrArg Complex.re (hform x x).symm⟩⟩
  exact ⟨E, he, hform, E.finrank_eq, hQ.sigPos_eq, hQ.sigNeg_eq⟩

end ClassicalFPP
