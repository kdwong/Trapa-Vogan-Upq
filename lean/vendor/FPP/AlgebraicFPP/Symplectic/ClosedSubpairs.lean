import AlgebraicFPP.ClosedCompactRestriction
import AlgebraicFPP.ReductiveGradingPairs
import SharedGK.RationalRepresentations.Reductivity
import SharedGK.Modules.Subpairs
import ClassicalFPP.UnitaryBlockInduction

/-! Restriction to algebraic subpairs in the two unitary inductions. -/

noncomputable section
open WithConv ClassicalFPP.RationalComodule ClassicalFPP.ReductiveGrading ClassicalFPP.ABPTV
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates A g} {Q : GKCoordinates B g}

/-- Finite type and reductivity are available from the given
presentations of the source and target compact groups. -/
def closedPresentation (P : GKCoordinates A g) [R : P.Presentation]
    {O : GKCoordinates B h} (S : O.Presentation) (f : A →ₐc[ℂ] B)
    (hf : Function.Surjective f) : (compactPullback P f).Presentation := by
  letI := R.pair.finite
  letI := R.pair.group.finiteType
  letI : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.of_surjective R.coord.symm.toBialgHom.toAlgHom R.coord.symm.surjective
  exact compactPullbackPresentation P f R hf S.separates S.linearReductivity

theorem compactPullback_restrict (P : GKCoordinates A g) (f : A →ₐc[ℂ] B) :
    PairCompactRestriction P (compactPullback P f) f :=
  ⟨⟨coordinateTangentMap f,coordinateTangentMap_functional f,rfl⟩,rfl⟩

theorem PairCompactRestriction.inclusion {f : A →ₐc[ℂ] B} (hf : PairCompactRestriction P Q f)
    (Y : AlgebraicGroupLieAlgebra ℂ B) :
    P.inclusion (coordinateTangentMap f Y) = Q.inclusion Y := by
  obtain ⟨⟨j,hj,e⟩,_⟩ := hf
  have hc : coordinateTangentMap f Y = j Y :=
    tangentFunctional_injective ((coordinateTangentMap_functional _ _).trans (hj Y).symm)
  rw [hc]
  exact DFunLike.congr_fun e Y

theorem PairCompactRestriction.point {f : A →ₐc[ℂ] B} (hf : PairCompactRestriction P Q f)
    (k : WithConv (B →ₐ[ℂ] ℂ)) (x : g) :
    atPoint k.ofConv Q.adjoint x = atPoint (pointPullback f k).ofConv P.adjoint x := by
  have eq : Q.adjoint = (compactPullback P f).adjoint := hf.2
  rw [eq,compactPullback_point]

theorem PairLieInclusion.point {R : GKCoordinates A h} {j : h →ₗ⁅ℂ⁆ g}
    (hi : PairLieInclusion R P j) (k : A →ₐ[ℂ] ℂ) (x : h) :
    j (atPoint k R.adjoint x) = atPoint k P.adjoint (j x) :=
  (atPoint_natural k j.toLinearMap hi.2 x).symm

/-- Stability under all compact points and containment of the compact Lie algebra. -/
structure StableLie (P : GKCoordinates A g) (U : LieSubalgebra ℂ g) : Prop where
  contains : ∀ Y, P.inclusion Y ∈ U
  invariant : ∀ p x, x ∈ U → atPoint p P.adjoint x ∈ U

namespace StableLie
variable {U : LieSubalgebra ℂ g} (H : StableLie P U)

theorem of_inclusion (R : GKCoordinates A U) (hi : PairLieInclusion R P U.incl) :
    StableLie P U where
  contains Y := by
    rw [← hi.1]
    exact (R.inclusion Y).property
  invariant p x hx := by
    let y : U := ⟨x,hx⟩
    change atPoint p P.adjoint (U.incl y) ∈ U
    rw [← hi.point p y]
    exact (atPoint p R.adjoint y).property

variable [R : P.Presentation]

/-- The adjoint coaction on the subalgebra. -/
def pair : GKCoordinates A U := by
  letI := R.pair.finite
  exact stablePair P R U H.contains H.invariant

theorem inclusion : PairLieInclusion H.pair P U.incl := by
  letI := R.pair.finite
  exact ⟨rfl,stablePair_adjoint P R U H.contains H.invariant⟩

instance presentation : H.pair.Presentation :=
  R.subalgebra H.pair H.inclusion.1 H.inclusion.2

end StableLie
end ClassicalFPP.UnitaryMatrixCoordinates
