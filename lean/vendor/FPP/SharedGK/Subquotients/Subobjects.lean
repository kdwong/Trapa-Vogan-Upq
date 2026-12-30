import SharedGK.Modules.Basic
import ClassicalFPP.PairCategory

/-! Subquotients of joint representations. -/

noncomputable section
open CategoryTheory
namespace ClassicalFPP.Representations

universe u

/-- A subquotient is a quotient of a submodule. Both maps preserve the
Lie action and compact coaction, the inclusion is injective, and the
quotient map is surjective. -/
def IsSubquotient
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] (X Y : Representations.{u} P) : Prop :=
  ∃ (N : Representations.{u} P) (i : N ⟶ Y) (q : N ⟶ X),
    Function.Injective (linearMap i) ∧ Function.Surjective (linearMap q)

end ClassicalFPP.Representations
