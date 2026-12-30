import SharedGK.Modules.Basic
import ClassicalFPP.RationalSemisimple
import ClassicalFPP.RationalComoduleProduct
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraSubquotients

/-! Splittings for rational comodules and complete reducibility on complex points. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule Representation
namespace ClassicalFPP.ABPTV
universe u
variable {K : Type*} [Group K] (G : ComplexAffineGroup K)

/-- Semisimplicity for rational representations of arbitrary dimension. -/
theorem semisimple (hr : G.IsReductive) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ G.Coord V) : IsSemisimpleRepresentation (action G c) :=
  let hd : G.Dense (MonoidHom.id K) := fun _ _ h ↦ G.separates h
  hd.semisimple hr (rational G c)

/-- Complete reducibility on the complex points follows from equivariant
sections for maps between finite-dimensional comodules. -/
theorem reductive_of_linearlyReductive (h : IsLinearlyReductive.{0} G.Coord) : G.IsReductive := by
  intro V _ _ _ ρ hρ
  obtain ⟨c, rfl, _⟩ := rational_iff_unique_coaction.mp hρ
  exact restriction_semisimple (points G) (separates G) h c

end ClassicalFPP.ABPTV

namespace ClassicalFPP.GKCoordinates.Presentation

universe u
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} (R : Presentation P)

include R in
/-- Reductivity of the given algebraic pair provides the compact-equivariant
sections in any coordinate algebra and in any universe. -/
theorem linearReductivity : IsLinearlyReductive.{u} A := by
  intro V W _ _ _ _ c d _ q hq
  let f := R.homEquiv c d q
  have h := ABPTV.semisimple R.pair.group R.pair.reductive (R.coaction c)
  obtain ⟨s, hs⟩ := exists_intertwining_lift_of_semisimple h f hq (IntertwiningMap.id _)
  exact ⟨(R.homEquiv d c).symm s, hs⟩

end ClassicalFPP.GKCoordinates.Presentation
