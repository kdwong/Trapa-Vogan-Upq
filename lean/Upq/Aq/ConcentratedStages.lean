import ClassicalFPP.FiniteDegreeTotalDerived
import ClassicalFPP.SectionTenAdditive
import ClassicalFPP.SectionFourZuckermanStages

/-! # Composition when the intermediate Zuckerman functor is concentrated -/
noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory CategoryTheory.Limits

namespace Upq.Aq.Nest
variable {A B C g : Type} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [Bialgebra ℂ B] [CommRing C] [Bialgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {R : GKCoordinates C g} [R.Presentation]
  (r : P.CompactRestriction Q) (s : Q.CompactRestriction R)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hR : EnvelopingCoaction.PreservesBracket R.adjoint)

local notation "F" => zuckermanFunctor (Q := R) hQ s.coordinate.toCoalgHom.toLinearMap
local notation "G" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def concentratedStages (X : Representations.{0} R) (p q : ℕ)
    (hc : ∀ n, n ≠ q → IsZero ((zuckermanDerived hQ hR s.coordinate.toCoalgHom.toLinearMap n).obj X)) :
    (zuckermanDerived hP hR (r.stages s).coordinate.toCoalgHom.toLinearMap (p+q)).obj X ≅
      (zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap p).obj
        ((zuckermanDerived hQ hR s.coordinate.toCoalgHom.toLinearMap q).obj X) := by
  letI := HasDerivedCategory.standard (Representations.{0} R)
  letI := HasDerivedCategory.standard (Representations.{0} Q)
  letI := HasDerivedCategory.standard (Representations.{0} P)
  letI := enoughInjectives hR
  letI := enoughInjectives hQ
  letI : (restrictCompactFunctor s).PreservesMonomorphisms :=
    ⟨fun f _ ↦ mono_of_injective _ (injective_of_mono f)⟩
  letI : (F).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (restrictCompactZuckermanAdjunction s hQ)
  letI : (G).Additive := (restrictCompactZuckermanAdjunction r hP).right_adjoint_additive
  rw [Nat.add_comm p q]
  refine (zuckermanStages_rightDerived r s hP hQ hR (q+p)).symm.app X ≪≫
    RightDerived.rightDerivedCompositionTopIsoObj (F) (G) X q p
      (fun n hn ↦ hc n (ne_of_gt hn)) ?_
  intro a m ha _
  have := SectionTen.derived_additive (G) m
  exact ((G).rightDerived m).map_isZero (hc a (ne_of_lt ha))

end Upq.Aq.Nest
end
