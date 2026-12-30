import ClassicalFPP.CoordinateConjugation

noncomputable section

open scoped ComplexConjugate TensorProduct

namespace ClassicalFPP.CoordinateConjugation

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B] (γ : CoordinateConjugation B)

private def derivation (D : Derivation ℂ B B) : Derivation ℂ B B :=
  Derivation.mk'
    (γ.equiv.toLinearMap.comp (D.toLinearMap.comp γ.equiv.toLinearMap)) (by
      intro a b
      change γ.equiv (D (γ.equiv (a * b))) =
        a • γ.equiv (D (γ.equiv b)) + b • γ.equiv (D (γ.equiv a))
      rw [γ.map_mul, D.leibniz]
      simp only [smul_eq_mul, _root_.map_add, γ.map_mul, γ.involutive a, γ.involutive b])

private theorem derivation_apply (D : Derivation ℂ B B) (b : B) :
    γ.derivation D b = γ.equiv (D (γ.equiv b)) := rfl

/-- Conjugation of left-invariant derivations on an algebraic group. -/
def tangent (D : AlgebraicGroupLieAlgebra ℂ B) : AlgebraicGroupLieAlgebra ℂ B :=
  ⟨γ.derivation D.val, by
    intro b
    change Coalgebra.comul (R := ℂ) (γ.derivation D.val b) =
      (γ.derivation D.val).toLinearMap.lTensor B (Coalgebra.comul (R := ℂ) b)
    rw [γ.derivation_apply, γ.comul, D.property, γ.comul]
    generalize Coalgebra.comul (R := ℂ) b = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul x y =>
      simp only [TensorProduct.congr_tmul, LinearMap.lTensor_tmul, γ.involutive x]
      rfl⟩

/-- Conjugation of tangent vectors agrees with conjugation of their coordinate functionals. -/
@[simp] theorem functional_tangent (D : AlgebraicGroupLieAlgebra ℂ B) :
    γ.functional (tangentFunctional B D) = tangentFunctional B (γ.tangent D) := by
  apply LinearMap.ext
  intro b
  change conj (Coalgebra.counit (R := ℂ) (D.val (γ.equiv b))) =
    Coalgebra.counit (R := ℂ) (γ.derivation D.val b)
  rw [γ.derivation_apply, γ.counit]

end ClassicalFPP.CoordinateConjugation

