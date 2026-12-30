import SharedGK.Modules.Basic
import SharedGK.DerivedFunctors.AdjunctionCounit
import SharedGK.CompactFunctors.CompactRestriction
import ClassicalFPP.ZuckermanDerived

/-! Interpretation of the compact adjunction on algebraic points. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

open Representations
variable {A B g : Type} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {Q : GKCoordinates B g}
  (E : P.Presentation) (F : Q.Presentation)
  (u : GKCoordinates.CompactRestriction P Q) (r : F.pair.CompactMap E.pair)
  (hu : ∀ k, E.point (r.hom k) = (F.point k).comp u.coordinate.toAlgHom)

/-- Restricting a compact coaction evaluates its coefficients on the subgroup. -/
def coefficientRestriction :
    letI := E
    letI := F
    restrictCompactFunctor u ≅ r.restrict := by
  letI := E
  letI := F
  exact NatIso.ofComponents (fun X ↦ by
    refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ?_ (fun _ _ ↦ rfl)
    intro k v
    let Z : Representations.{0} P := X
    letI := Z.coaction
    let d := TauCeti.Comodule.Corestrict (M := Z.V) u.coordinate.toCoalgHom
    refine (F.action_apply d k v).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (DFunLike.congr_fun
      Z.action_coaction (r.hom k)) v)
    refine Eq.trans ?_ (E.action_apply Z.coaction (r.hom k) v).symm
    rw [hu]
    change LinearMap.tensorComponent (F.point k).toLinearMap
        (TensorProduct.map LinearMap.id u.coordinate.toCoalgHom.toLinearMap (Z.coact v)) =
      LinearMap.tensorComponent ((F.point k).comp u.coordinate.toAlgHom).toLinearMap (Z.coact v)
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl) (fun _ ↦ GK.hom_ext rfl)

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
local notation "Γ" => zuckermanFunctor (P := P) (Q := Q) hP u.coordinate.toCoalgHom.toLinearMap
local notation "α" => restrictCompactZuckermanAdjunction u hP

/-- The right adjoints of the two expressions for compact restriction. -/
def coefficientZuckerman :
    letI := E
    letI := F
    Γ ≅ r.zuckerman := by
  letI := E
  letI := F
  exact Adjunction.rightAdjointUniq
    ((α).ofNatIsoLeft (coefficientRestriction E F u r hu)) r.zuckermanAdjunction

theorem coefficientZuckerman_counit (X : GK.{0} F.pair) :
    letI := E
    letI := F
    ∀ v : ((Γ).obj X).V, GK.linear (r.zuckermanAdjunction.counit.app X)
        (GK.linear ((coefficientZuckerman E F u r hu hP).hom.app X) v) =
      GK.linear ((α).counit.app X) v := by
  letI := E
  letI := F
  intro v
  have hc := rightComparison_counit α r.zuckermanAdjunction (coefficientRestriction E F u r hu) X
  exact congrArg (fun f : r.restrict.obj ((Γ).obj X) ⟶ X ↦ GK.linear f v) hc

end ClassicalFPP.ABPTV
