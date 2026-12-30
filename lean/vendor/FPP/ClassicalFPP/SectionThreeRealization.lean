import SharedGK.Subquotients.SubquotientCriterion
import ClassicalFPP.SectionThreeClassicalRange
import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.PairSubquotients

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.SectionThree

open Representations Langlands.HarishChandra

universe u

/-- A nonzero comparison between irreducible joint modules is an actual
isomorphism. Both the Lie action and the compact coaction are preserved. -/
theorem pair_comparison_bijective_of_irreducible
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (f : X ⟶ Y) (hf : f ≠ 0) :
    Function.Bijective (linearMap f) :=
  ⟨hX.injective f hf, hY.surjective f hf⟩

/-- The comparison in the good range is an isomorphism of joint modules. -/
def irreduciblePairComparisonIso
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (f : X ⟶ Y) (hf : f ≠ 0) :
    X ≅ Y :=
  Representations.isoOfBijective f (pair_comparison_bijective_of_irreducible hX hY f hf)

/-- A nonzero irreducible subquotient of an irreducible joint module is
isomorphic to that module. No comparison map from the entire module to
the selected constituent is assumed. -/
theorem nonempty_iso_of_irreducible_subquotient
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (hsub : Representations.IsSubquotient X Y) :
    Nonempty (X ≅ Y) := by
  have := hX.simple
  have := hY.simple
  exact hsub.toGK.nonempty_iso

end ClassicalFPP.SectionThree
