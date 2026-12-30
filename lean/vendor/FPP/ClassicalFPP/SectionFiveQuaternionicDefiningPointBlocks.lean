import ClassicalFPP.SectionFiveQuaternionicDefiningBlockEquiv
import ClassicalFPP.SectionFiveQuaternionicCompactDefining
import ClassicalFPP.RationalComoduleProduct

/-! The original rational defining representation in symplectic block coordinates. -/

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open Langlands.ClassicalAndExceptionalGroups Matrix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- Evaluation of the original defining representation, reindexed by its
two symplectic blocks, is multiplication by the reindexed universal matrix. -/
theorem quaternionicCompactDefining_atPoint_blocks (r : ℕ)
    (f : (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) →ₐ[ℂ] ℂ)
    (v : Fin (r + r) → ℂ) :
    (fun i : Fin r ⊕ Fin r =>
      atPoint f (quaternionicCompactDefiningRepresentation r) v (finSumFinEquiv i)) =
    (toSymplecticBlocks r ℂ ((quaternionicCompactUniversal r).val.map f)).mulVec
      (fun i : Fin r ⊕ Fin r => v (finSumFinEquiv i)) := by
  have hM : toSymplecticBlocks r ℂ
      (LinearMap.toMatrix' (atPoint f (quaternionicCompactDefiningRepresentation r))) =
      toSymplecticBlocks r ℂ ((quaternionicCompactUniversal r).val.map f) := by
    rw [← quaternionicCompactDefiningRepresentation_point r f]
    rfl
  rw [← hM]
  have hh := congrArg
    (fun g : (Fin r ⊕ Fin r → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin r → ℂ) =>
      g (fun i => v (finSumFinEquiv i)))
    (Matrix.mulVecLin_reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (LinearMap.toMatrix' (atPoint f (quaternionicCompactDefiningRepresentation r))))
  have hv : (LinearMap.funLeft ℂ ℂ finSumFinEquiv.symm
      (fun i : Fin r ⊕ Fin r => v (finSumFinEquiv i))) = v := by
    funext j
    simp only [LinearMap.funLeft_apply, Equiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_apply, hv, Matrix.mulVecLin_apply,
    LinearMap.toMatrix'_mulVec] at hh
  exact hh.symm

/-- The rational defining representation on the block-indexed vector space. -/
@[instance_reducible] def quaternionicCompactBlockDefining (r : ℕ) :
    RationalRepresentation (quaternionicCompactCoordinateAlgebra r)
      (Fin r ⊕ Fin r → ℂ) :=
  transport (quaternionicCompactDefiningRepresentation r)
    (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).symm

/-- Algebraic points act on the block-indexed defining space by the
standard symplectic matrix. -/
theorem quaternionicCompactBlockDefining_atPoint (r : ℕ)
    (f : (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) →ₐ[ℂ] ℂ)
    (v : Fin r ⊕ Fin r → ℂ) :
    atPoint f (quaternionicCompactBlockDefining r) v =
      (toSymplecticBlocks r ℂ ((quaternionicCompactUniversal r).val.map f)).mulVec v := by
  let e : (Fin r ⊕ Fin r → ℂ) ≃ₗ[ℂ] (Fin (r + r) → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).symm
  letI := quaternionicCompactDefiningRepresentation r
  letI := quaternionicCompactBlockDefining r
  have hn := atPoint_natural f e.toLinearMap
    (transportHom (quaternionicCompactDefiningRepresentation r) e).map_coact v
  apply e.injective
  change e.toLinearMap (atPoint f (transport (quaternionicCompactDefiningRepresentation r) e) v) =
    e.toLinearMap _
  rw [← hn]
  apply (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).injective
  change (fun i : Fin r ⊕ Fin r =>
      atPoint f (quaternionicCompactDefiningRepresentation r) (e v) (finSumFinEquiv i)) =
    (fun i : Fin r ⊕ Fin r =>
      (e ((toSymplecticBlocks r ℂ ((quaternionicCompactUniversal r).val.map f)).mulVec v))
        (finSumFinEquiv i))
  have hv (w : Fin r ⊕ Fin r → ℂ) :
      (fun i : Fin r ⊕ Fin r => (e w) (finSumFinEquiv i)) = w :=
    (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).apply_symm_apply w
  rw [hv]
  simpa only [hv] using quaternionicCompactDefining_atPoint_blocks r f (e v)

end ClassicalFPP.SectionFive
