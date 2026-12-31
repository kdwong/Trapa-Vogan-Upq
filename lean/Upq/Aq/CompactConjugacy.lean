import Upq.Aq.PermutationMap
import Upq.Aq.ExteriorAction
import SharedGK.CharacterTwists.DerivedTwist

/-! # Compact conjugacy of the derived Zuckerman functors -/

noncomputable section
open ClassicalFPP CategoryTheory RationalComodule WithConv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Matching
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] AlgHom.convGroup
variable {p q : ℕ} {I J : Columns} {G : UnitaryPair p q}
  {P : Parabolic G I} {Q : Parabolic G J} (d : Matching P Q)
set_option backward.isDefEq.respectTransparency false

abbrev ambient := d.mapPair.restrict Q.realized.connected

theorem action (X : Representations.{0} P.N.ambientPair) (x : G.g) (v : X.V) :
    (d.ambient.obj X).action x v = X.action (d.change x) v := rfl

def undo (X : Representations.{0} P.N.ambientPair) :
    X ≅ d.symm.ambient.obj (d.ambient.obj X) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    ((show ConnectedPair P.N.ambientPair from P.realized.connected).intertwines _ ?_)
  intro x v
  change X.action x v = X.action (d.change (d.symm.change x)) v
  rw [d.reverse]

def undoIso : 𝟭 _ ≅ d.ambient ⋙ d.symm.ambient :=
  NatIso.ofComponents d.undo fun _ ↦ hom_ext (LinearMap.ext fun _ ↦ rfl)

def equivalence : Representations.{0} P.N.ambientPair ≌ Representations.{0} Q.N.ambientPair :=
  CategoryTheory.Equivalence.mk d.ambient d.symm.ambient d.undoIso
    d.symm.undoIso.symm

instance : d.ambient.Additive where
  map_add := hom_ext (LinearMap.ext fun _ ↦ rfl)

def restricted (X : Representations.{0} G.pair) :
    restrictCompact Q.N.compact X ≅ d.ambient.obj (restrictCompact P.N.compact X) := by
  let k := Rows.permutation G d.top d.bot
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv ((pointRepresentation X.coaction).asGroupHom k)
  refine isoOfLinearEquiv e
    ((show ConnectedPair Q.N.ambientPair from Q.realized.connected).intertwines _ ?_)
  intro x v
  change atPoint k.ofConv X.coaction (X.action x v) =
    X.action (d.change x) (atPoint k.ofConv X.coaction v)
  rw [X.atPoint_action,d.inner]

def restrictionIso : 𝟭 _ ⋙ restrictCompactFunctor Q.N.compact ≅
    restrictCompactFunctor P.N.compact ⋙ d.ambient := by
  refine NatIso.ofComponents d.restricted ?_
  intro X Y f
  apply hom_ext
  apply LinearMap.ext
  intro v
  exact atPoint_natural (Rows.permutation G d.top d.bot).ofConv (c := X.coaction)
    (d := Y.coaction) (linearMap f) (morphism_intertwines f).2.symm v

open WeylTensor

set_option maxHeartbeats 1200000 in
def derivedIso (j : ℕ) :
    derived P j ⋙ 𝟭 _ ≅ d.ambient ⋙ derived Q j := by
  let := enoughInjectives P.N.ambient_bracket
  let := enoughInjectives Q.N.ambient_bracket
  have : d.ambient.IsEquivalence := inferInstanceAs d.equivalence.functor.IsEquivalence
  have : d.symm.ambient.IsEquivalence := inferInstanceAs d.equivalence.inverse.IsEquivalence
  have : d.ambient.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  let a : d.symm.ambient ⊣ d.ambient := d.equivalence.symm.toAdjunction
  exact RightDerived.projectionIsoOfLeftAdjoints
    (restrictCompactZuckermanAdjunction Q.N.compact G.algebraic.preservesBracket)
    (restrictCompactZuckermanAdjunction P.N.compact G.algebraic.preservesBracket)
    Adjunction.id a d.symm.restrictionIso j

end Upq.Aq.Pf.Matching
end
