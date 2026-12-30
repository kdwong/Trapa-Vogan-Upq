import ClassicalFPP.SectionFiveQuaternionicRationalLie
import ClassicalFPP.SectionFiveMinusculeRoots
import ClassicalFPP.SectionFiveQuaternionicCompactDifferential

/-! The defining rational differential in symplectic block coordinates. -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open Langlands.ClassicalAndExceptionalGroups LieAlgebra Matrix
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFive

/-- Under the symplectic block indexing, the differentiated defining rational
representation is the standard defining representation of the symplectic Lie algebra. -/
theorem quaternionicCompactDefining_lieAction_blocks (r : ℕ)
    (Z : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r))
    (v : Fin (r + r) → ℂ) :
    letI := quaternionicCompactDefiningRepresentation r
    (fun i : Fin r ⊕ Fin r => lieAction (Fin (r + r) → ℂ) Z v (finSumFinEquiv i)) =
      minusculeDefiningLieHom (quaternionicCompactDefiningLieEquiv r Z)
        (fun i : Fin r ⊕ Fin r => v (finSumFinEquiv i)) := by
  letI := quaternionicCompactDefiningRepresentation r
  have hM : toSymplecticBlocks r ℂ
        (LinearMap.toMatrix' (lieAction (Fin (r + r) → ℂ) Z)) =
      (quaternionicCompactDefiningLieEquiv r Z).val := rfl
  change (fun i : Fin r ⊕ Fin r =>
      lieAction (Fin (r + r) → ℂ) Z v (finSumFinEquiv i)) =
    Matrix.toLin' ((quaternionicCompactDefiningLieEquiv r Z).val)
      (fun i : Fin r ⊕ Fin r => v (finSumFinEquiv i))
  rw [← hM]
  have hh := congrArg
    (fun f : (Fin r ⊕ Fin r → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin r → ℂ) =>
      f (fun i => v (finSumFinEquiv i)))
    (Matrix.mulVecLin_reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (LinearMap.toMatrix' (lieAction (Fin (r + r) → ℂ) Z)))
  have hv : (LinearMap.funLeft ℂ ℂ finSumFinEquiv.symm
      (fun i : Fin r ⊕ Fin r => v (finSumFinEquiv i))) = v := by
    funext j
    simp only [LinearMap.funLeft_apply, Equiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_apply, hv, Matrix.mulVecLin_apply,
    LinearMap.toMatrix'_mulVec] at hh
  change (toSymplecticBlocks r ℂ
      (LinearMap.toMatrix' (lieAction (Fin (r + r) → ℂ) Z))).mulVec
        (fun i : Fin r ⊕ Fin r => v (finSumFinEquiv i)) =
      (fun i : Fin r ⊕ Fin r => lieAction (Fin (r + r) → ℂ) Z v (finSumFinEquiv i)) at hh
  exact hh.symm

end ClassicalFPP.SectionFive
