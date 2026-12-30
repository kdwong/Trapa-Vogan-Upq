import ClassicalFPP.SectionFiveQuaternionicDefiningLieAction

/-! Equivalence of the original defining Lie module and the two-block symplectic module. -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open LieAlgebra Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFive

/-- The differentiated rational defining action, pulled back along the
symplectic tangent isomorphism. -/
def originalDefiningSymplecticLieHom (r : ℕ) :
    LieAlgebra.Symplectic.sp (Fin r) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin (r + r) → ℂ) := by
  letI := quaternionicCompactDefiningRepresentation r
  exact (lieAction (Fin (r + r) → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv r).symm.toLieHom

theorem originalDefining_block_intertwining (r : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin r) ℂ) (v : Fin (r + r) → ℂ) :
    (fun i : Fin r ⊕ Fin r =>
      originalDefiningSymplecticLieHom r X v (finSumFinEquiv i)) =
    minusculeDefiningLieHom X (fun i : Fin r ⊕ Fin r => v (finSumFinEquiv i)) := by
  letI := quaternionicCompactDefiningRepresentation r
  have h := quaternionicCompactDefining_lieAction_blocks r
    ((quaternionicCompactDefiningLieEquiv r).symm X) v
  change (fun i : Fin r ⊕ Fin r =>
      lieAction (Fin (r + r) → ℂ)
        ((quaternionicCompactDefiningLieEquiv r).symm X) v (finSumFinEquiv i)) = _
  simpa only [LieEquiv.apply_symm_apply] using h

/-- Reindexing the defining representation by its two symplectic blocks
intertwines the original rational differential and the standard action. -/
def originalDefiningBlockLieEquiv (r : ℕ) :
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin (r + r) → ℂ) :=
        LieRingModule.compLieHom _ (originalDefiningSymplecticLieHom r)
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin (r + r) → ℂ) :=
        LieModule.compLieHom _ (originalDefiningSymplecticLieHom r)
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin r ⊕ Fin r → ℂ) :=
        LieRingModule.compLieHom _ minusculeDefiningLieHom
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin r ⊕ Fin r → ℂ) :=
        LieModule.compLieHom _ minusculeDefiningLieHom
    (Fin (r + r) → ℂ) ≃ₗ⁅ℂ, LieAlgebra.Symplectic.sp (Fin r) ℂ⁆
      (Fin r ⊕ Fin r → ℂ) := by
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin (r + r) → ℂ) :=
    LieRingModule.compLieHom _ (originalDefiningSymplecticLieHom r)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin (r + r) → ℂ) :=
    LieModule.compLieHom _ (originalDefiningSymplecticLieHom r)
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin r ⊕ Fin r → ℂ) :=
    LieRingModule.compLieHom _ minusculeDefiningLieHom
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin r ⊕ Fin r → ℂ) :=
    LieModule.compLieHom _ minusculeDefiningLieHom
  exact { LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv with
    map_lie' := by
      intro X v
      exact originalDefining_block_intertwining r X v }

end ClassicalFPP.SectionFive
