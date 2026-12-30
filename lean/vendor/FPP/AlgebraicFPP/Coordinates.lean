import SharedGK.HermitianForms.Hermitian
import ClassicalFPP.SeparatingPointRestriction
import SharedGK.Subquotients.Multiplicities
import AlgebraicFPP.HCObject

/-! The rational coaction of an arbitrary algebraic Harish-Chandra module,
including the modules on the factors of a Levi subgroup. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
open ClassicalFPP.RationalComodule WithConv
namespace ClassicalFPP.ABPTV
universe u

section
variable {l : Type u} [LieRing l] [LieAlgebra ℂ l]
variable {A : Type u} [CommRing A] [HopfAlgebra ℝ A]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (L : S.Presentation) (J : HC.{u} L.pair)

private theorem compactAsRestriction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) :
    L.action c = (pointRepresentation c).comp L.pointsEquiv.toMonoidHom := by
  apply MonoidHom.ext
  intro k
  exact LinearMap.ext (L.action_apply c k)

/-- The full isotypic subspace is unchanged on passing to the coaction. -/
theorem inCoordinates_isotypic (τ : CompactType A) :
    isotypic (L.action τ.action) J.obj.compactAction = τ.isotypic (inCoordinates L J).coaction := by
  rw [← inCoordinates_compact L J]
  have h : SeparatingPointFamily fun k ↦ (L.pointsEquiv k).ofConv := by
    intro a b he
    apply L.separates a b
    intro p
    obtain ⟨k, rfl⟩ := L.point_surjective p
    exact he k
  letI := τ.action
  letI := (inCoordinates (P := S) L J).coaction
  rw [compactAsRestriction L τ.action, compactAsRestriction L,
    restriction_isotypic L.pointsEquiv.toMonoidHom h, range_evaluation]
  all_goals rfl

end
end ClassicalFPP.ABPTV
