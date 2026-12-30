import AlgebraicFPP.Symplectic.InnerCoordinates
import SharedGK.RationalRepresentations.ComplexPoints
import SharedGK.RationalRepresentations.Points
import ClassicalFPP.TangentHopfQuotient

/-! The differential of conjugation in an arbitrary presentation of a Harish–Chandra pair. -/

noncomputable section
open WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g}

local notation "Pts" => WithConv (A →ₐ[ℂ] ℂ)

namespace GKCoordinates.Presentation

/-- The prescribed group identifies with all complex points. -/
def allPoints (S : P.Presentation) : S.K →* WithConv (A →ₐ[ℂ] ℂ) :=
  (pointPullback S.coord.toBialgHom).comp (ABPTV.points S.pair.group)

theorem allPoints_onto (S : P.Presentation) : Function.Surjective S.allPoints := by
  intro p
  obtain ⟨k,hk⟩ := S.point_surjective p.ofConv
  exact ⟨k,WithConv.ofConv_injective hk⟩

private theorem tangent_inner (S : P.Presentation) (k : S.K)
    {Y Z : S.pair.group.Lie} (h : S.pair.group.IsConjugateTangent k Y Z) :
    coordinateTangentMap (innerCoordinateEquiv S.separates (S.allPoints k)).toBialgHom
      (S.tangent Y) = S.tangent Z := by
  let U := innerCoordinateEquiv S.separates (S.allPoints k)
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional,← S.differential,← S.differential]
  apply LinearMap.ext
  intro x
  obtain ⟨b,hb,he⟩ := h (S.coord x)
  have eq : S.coord (U x) = b := by
    apply S.pair.group.separates
    intro l
    rw [hb]
    have ht : toConv ((S.allPoints l).ofConv.comp U.toAlgEquiv.toAlgHom) =
        S.allPoints (k * l * k⁻¹) := by
      rw [map_mul,map_mul,S.allPoints.map_inv]
      exact innerCoordinateEquiv_point _ _ _
    exact congrArg (fun t : Pts ↦ t.ofConv x) ht
  change S.pair.group.tangent Y (S.coord (U x)) = S.pair.group.tangent Z (S.coord x)
  rw [eq,he]

theorem atPoint_inner_tangent (S : P.Presentation) (p : Pts)
    (D : AlgebraicGroupLieAlgebra ℂ A) :
    atPoint p.ofConv P.adjoint (P.inclusion D) =
      P.inclusion (coordinateTangentMap (innerCoordinateEquiv S.separates p).toBialgHom D) := by
  obtain ⟨k,rfl⟩ := S.allPoints_onto p
  obtain ⟨Y,rfl⟩ := S.onto D
  obtain ⟨Z,hZ,e⟩ := S.pair.equivariant k Y
  rw [S.tangent_inner k hZ,S.embedding,S.embedding,e]
  exact LinearMap.congr_fun (S.adjoint k) _

/-- The adjoint action of an algebraic point by Lie automorphisms. -/
def adjointEquiv (S : P.Presentation) (p : Pts) : g ≃ₗ⁅ℂ⁆ g := by
  refine LieEquiv.ofBijective
    { toLinearMap := atPoint p.ofConv P.adjoint
      map_lie' := ?_ } ((pointRepresentation P.adjoint).apply_bijective p)
  · intro x y
    obtain ⟨k,rfl⟩ := S.allPoints_onto p
    change atPoint (S.point k) P.adjoint ⁅x,y⁆ =
      ⁅atPoint (S.point k) P.adjoint x,atPoint (S.point k) P.adjoint y⁆
    change atPoint ((S.pair.group.point k).comp S.coord.toBialgHom.toAlgHom) P.adjoint ⁅x,y⁆ = _
    have hk : atPoint (S.point k) P.adjoint = S.pair.adjoint k := S.adjoint k
    exact (LinearMap.congr_fun hk _).trans
      ((S.pair.map_lie k x y).trans
        (congrArg₂ (fun u v : g ↦ ⁅u,v⁆)
          (LinearMap.congr_fun hk x).symm (LinearMap.congr_fun hk y).symm))

theorem adjointEquiv_apply (S : P.Presentation) (p : Pts) (x : g) :
    S.adjointEquiv p x = atPoint p.ofConv P.adjoint x := rfl

end GKCoordinates.Presentation
end ClassicalFPP
