import ClassicalFPP.ActionCoinvariantDual
import ClassicalFPP.PairFiniteDual
import ClassicalFPP.RationalActionCoinvariantDual

noncomputable section

namespace ClassicalFPP.Representations

open LieCochain RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (hA : AlgebraicPointsSeparate A)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (L : LieSubalgebra ℂ g)

/-- For an actual finite-dimensional algebraic joint module, invariants of its
ordinary contragredient under a Lie subalgebra are the dual of its coinvariants. -/
def finiteDualSubalgebraInvariantsEquiv :
    Module.Dual ℂ (ActionCoinvariants (T.action.toLinearMap.comp L.incl.toLinearMap)) ≃ₗ[ℂ]
      actionInvariantSubmodule ((finiteDualModule hA T).action.toLinearMap.comp L.incl.toLinearMap) :=
  dualActionCoinvariantsEquiv _ _ (fun x φ v ↦ finiteDualModule_action_apply hA T (L.incl x) φ v)

variable (cL : TauCeti.Comodule ℂ A L)
  (hL : L.incl.toLinearMap.rTensor A ∘ₗ cL.coact = P.adjoint.coact ∘ₗ L.incl.toLinearMap)

omit [FiniteDimensional ℂ T.V] in
include hL in
private theorem subalgebraAction_atPoint (p : A →ₐ[ℂ] ℂ) (x : L) (v : T.V) :
    atPoint p T.coaction (T.action (L.incl x) v) =
      T.action (L.incl (atPoint p cL x)) (atPoint p T.coaction v) := by
  have hi : atPoint p P.adjoint (L.incl x) = L.incl (atPoint p cL x) :=
    atPoint_natural p L.incl.toLinearMap hL x
  rw [← hi]
  exact T.atPoint_action p (L.incl x) v

omit [FiniteDimensional ℂ T.V] in
/-- The actual rational compact coaction on coinvariants for a stable Lie subalgebra. -/
abbrev subalgebraCoinvariantComodule :
    TauCeti.Comodule ℂ A (ActionCoinvariants (T.action.toLinearMap.comp L.incl.toLinearMap)) :=
  actionCoinvariantComodule cL T.coaction (T.action.toLinearMap.comp L.incl.toLinearMap) hA
    (subalgebraAction_atPoint T L cL hL)

variable [FiniteDimensional ℂ L]

/-- The restricted rational coaction on actual contragredient invariants. -/
abbrev finiteDualSubalgebraInvariantComodule :
    TauCeti.Comodule ℂ A
      (actionInvariantSubmodule ((finiteDualModule hA T).action.toLinearMap.comp L.incl.toLinearMap)) :=
  contragredientInvariantComodule cL T.coaction (T.action.toLinearMap.comp L.incl.toLinearMap) hA
    (subalgebraAction_atPoint T L cL hL)
    ((finiteDualModule hA T).action.toLinearMap.comp L.incl.toLinearMap)
    (fun x φ v ↦ finiteDualModule_action_apply hA T (L.incl x) φ v)

/-- For actual algebraic joint modules, the dual-coinvariant identification is rationally equivariant. -/
def finiteDualSubalgebraInvariantsHom :
    letI := finiteDual (subalgebraCoinvariantComodule hA T L cL hL) hA
    letI := finiteDualSubalgebraInvariantComodule hA T L cL hL
    TauCeti.Comodule.Hom ℂ A
      (Module.Dual ℂ (ActionCoinvariants (T.action.toLinearMap.comp L.incl.toLinearMap)))
      (actionInvariantSubmodule ((finiteDualModule hA T).action.toLinearMap.comp L.incl.toLinearMap)) :=
  rationalDualActionCoinvariantsHom cL T.coaction (T.action.toLinearMap.comp L.incl.toLinearMap) hA
    (subalgebraAction_atPoint T L cL hL)
    ((finiteDualModule hA T).action.toLinearMap.comp L.incl.toLinearMap)
    (fun x φ v ↦ finiteDualModule_action_apply hA T (L.incl x) φ v)

@[simp] theorem finiteDualSubalgebraInvariantsHom_toLinearMap :
    letI := finiteDual (subalgebraCoinvariantComodule hA T L cL hL) hA
    letI := finiteDualSubalgebraInvariantComodule hA T L cL hL
    (finiteDualSubalgebraInvariantsHom hA T L cL hL).toLinearMap =
      (finiteDualSubalgebraInvariantsEquiv hA T L).toLinearMap := rfl

end ClassicalFPP.Representations
