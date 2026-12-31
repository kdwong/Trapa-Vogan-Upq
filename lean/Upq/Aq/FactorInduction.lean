import Upq.Aq.ConnectedCounit

/-! # Change of compact group on one direct factor -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace Upq.Aq.Nest.Factor
variable {C B g h : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates C g} {M : GKCoordinates B h}
variable {D E : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
  {P' : GKCoordinates D g} {M' : GKCoordinates E h}
  [P.Presentation] [M.Presentation] [P'.Presentation] [M'.Presentation]
  (a : Factor M P) (b : Factor M' P') (r : P.CompactRestriction P') (s : M.CompactRestriction M')
  (p : EnvelopingCoaction.PreservesBracket P.adjoint)
  (m : EnvelopingCoaction.PreservesBracket M.adjoint)
  (e : a.proj.lie = b.proj.lie)
local notation "F" => functorZ r p
local notation "H" => functorZ s m
set_option backward.isDefEq.respectTransparency false

include e in
theorem forward (X : Representations.{0} P') :
    ∃ f : ((F).obj X).V →ₗ[ℂ] ((H).obj (b.inflate.obj X)).V,
      (∀ x v, f (((F).obj X).action (a.proj.lie x) v) =
        ((H).obj (b.inflate.obj X)).action x (f v)) ∧
      ∀ v, counitZ s m (b.inflate.obj X) (f v) = counitZ r p X v := by
  apply lift s m b.big (b.inflate.obj X) (a.inflate.obj ((F).obj X)) (counitZ r p X)
  intro x v
  change counitZ r p X (((F).obj X).action (a.proj.lie x) v) = X.action (b.proj.lie x) _
  rw [← e]
  exact counit_action r p X _ _

include e in
theorem reverse (X : Representations.{0} P') :
    ∃ g : ((H).obj (b.inflate.obj X)).V →ₗ[ℂ] ((F).obj X).V,
      ∀ v, counitZ r p X (g v) = counitZ s m (b.inflate.obj X) v := by
  have hh : ∀ (x : g) (v : ((H).obj (b.inflate.obj X)).V),
      counitZ s m (b.inflate.obj X) (((H).obj (b.inflate.obj X)).action (a.incl.lie x) v)
      = X.action x (counitZ s m (b.inflate.obj X) v) := by
    intro x v
    refine (counit_action s m (b.inflate.obj X) (a.incl.lie x) v).trans ?_
    change X.action (b.proj.lie (a.incl.lie x)) _ = _
    rw [← e,a.split]
  exact (lift r p b.small X (a.pull.obj ((H).obj (b.inflate.obj X)))
    (counitZ s m (b.inflate.obj X)) hh).imp fun _ h ↦ h.2

include e in
theorem comparison (X : Representations.{0} P') :
    ∃ t : a.inflate.obj ((F).obj X) ≅ (H).obj (b.inflate.obj X),
      ∀ v, counitZ s m (b.inflate.obj X) (linearMap t.hom v) = counitZ r p X v := by
  obtain ⟨f,hf,fe⟩ := a.forward b r s p m e X
  obtain ⟨g,ge⟩ := a.reverse b r s p m e X
  let l : ((F).obj X).V ≃ₗ[ℂ] ((H).obj (b.inflate.obj X)).V :=
    { toLinearMap := f
      invFun := g
      left_inv := fun v ↦ injective r p a.small X ((ge (f v)).trans (fe v))
      right_inv := fun v ↦ injective s m a.big (b.inflate.obj X) ((fe (g v)).trans (ge v)) }
  exact ⟨isoOfLinearEquiv (X := a.inflate.obj ((F).obj X)) (Y := (H).obj (b.inflate.obj X))
    l (a.big.intertwines _ hf), fe⟩

def commuteZ (e : a.proj.lie = b.proj.lie) :
    (F) ⋙ a.inflate ≅ b.inflate ⋙ (H) := by
  choose t ht using a.comparison b r s p m e
  refine NatIso.ofComponents t ?_
  intro X Y f
  apply hom_ext
  apply LinearMap.ext
  intro v
  change linearMap (t Y).hom (linearMap ((F).map f) v) =
    linearMap ((H).map (b.inflate.map f)) (linearMap (t X).hom v)
  apply injective s m a.big (b.inflate.obj Y)
  rw [ht,natural,natural,ht]
  rfl

/-- A compact direct factor can be left unchanged when taking the
derived Zuckerman functor on the other factor. -/
def derived (e : a.proj.lie = b.proj.lie)
    (p' : EnvelopingCoaction.PreservesBracket P'.adjoint)
    (m' : EnvelopingCoaction.PreservesBracket M'.adjoint)
    (hE : IsLinearlyReductive.{0} E) (n : ℕ) :
    zuckermanDerived p p' r.coordinate.toCoalgHom.toLinearMap n ⋙ a.inflate ≅
      b.inflate ⋙ zuckermanDerived m m' s.coordinate.toCoalgHom.toLinearMap n := by
  let := enoughInjectives p'
  let := enoughInjectives m'
  have := b.preserves hE
  exact RightDerived.projectionIso (F) a.inflate b.inflate (a.commuteZ b r s p m e) n

end Upq.Aq.Nest.Factor
end
