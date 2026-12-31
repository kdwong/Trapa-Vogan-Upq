import Upq.Aq.CompactComplement
import ClassicalFPP.LieInductionCompactBaseChange

/-! # The Zuckerman counit for a connected target group -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

namespace Upq.Aq.Nest

variable {C B g : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] {M : GKCoordinates B g} [M.Presentation]
  (r : P.CompactRestriction M) (p : EnvelopingCoaction.PreservesBracket P.adjoint)

abbrev functorZ : Representations.{0} M ⥤ Representations.{0} P :=
  zuckermanFunctor (Q := M) p r.coordinate.toCoalgHom.toLinearMap

abbrev counitZ (X : Representations.{0} M) : ((functorZ r p).obj X).V →ₗ[ℂ] X.V :=
  X.zuckermanCounit.{0,0} (P := P) p r.coordinate.toCoalgHom.toLinearMap

theorem counit_action (X : Representations.{0} M) (x : g) (v : ((functorZ r p).obj X).V) :
    counitZ r p X (((functorZ r p).obj X).action x v) = X.action x (counitZ r p X v) :=
  (morphism_intertwines ((restrictCompactZuckermanAdjunction r p).counit.app X)).1 _ _

theorem injective (hP : ConnectedPair P) (X : Representations.{0} M) :
    Function.Injective (counitZ r p X) := by
  let U := (functorZ r p).obj X
  let L := counitZ r p X
  let T := hP.stable U (LinearMap.ker L) (by
    intro x v h
    rw [LinearMap.mem_ker]
    exact (counit_action r p X x v).trans ((congrArg (X.action x) (show L v = 0 from h)).trans
      (map_zero _)))
  have hz := (isZuckerman_zuckermanModule.{0,0} (P := P) X p
    r.coordinate.toCoalgHom.toLinearMap).map_ext
    T.inclusion_intertwines (intertwines_zero T.asGK U)
    (LinearMap.ext fun t ↦ (show L t.val = 0 from t.property).trans (map_zero L).symm)
  exact (injective_iff_map_eq_zero _).mpr fun v hv ↦ LinearMap.congr_fun hz ⟨v,hv⟩

theorem natural {X Y : Representations.{0} M} (f : X ⟶ Y) (v : ((functorZ r p).obj X).V) :
    counitZ r p Y (linearMap ((functorZ r p).map f) v) = linearMap f (counitZ r p X v) :=
  LinearMap.congr_fun (congrArg linearMap ((restrictCompactZuckermanAdjunction r p).counit.naturality f)) v

theorem lift (hM : ConnectedPair M) (X : Representations.{0} M) (Y : Representations.{0} P)
    (f : Y.V →ₗ[ℂ] X.V) (hf : ∀ x y, f (Y.action x y) = X.action x (f y)) :
    ∃ t : Y.V →ₗ[ℂ] ((functorZ r p).obj X).V,
      (∀ x y, t (Y.action x y) = ((functorZ r p).obj X).action x (t y)) ∧
      ∀ v, counitZ r p X (t v) = f v := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := (isZuckerman_zuckermanModule.{0,0} (P := P) X p
    r.coordinate.toCoalgHom.toLinearMap).2 Y f
      ((restrictCompact_intertwines_iff r _ _ _).mp (hM.intertwines (Y := restrictCompact r Y) (Z := X) f hf))
  exact ⟨t,ht.1,LinearMap.congr_fun he⟩

end Upq.Aq.Nest
end
