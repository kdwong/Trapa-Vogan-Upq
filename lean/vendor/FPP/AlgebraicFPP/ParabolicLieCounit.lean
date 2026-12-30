import AlgebraicFPP.LeviComparisonCounit
import AlgebraicFPP.ConnectedAlgebraicCover
import ClassicalFPP.RationalInducedPair
import ClassicalFPP.ParabolicInflation

/-! Lifting the parabolic evaluation to rational pairs. -/
noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace RationalCoinduction
open Representations RationalComodule

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {p l m : LieSubalgebra ℂ g}
  {T : GKCoordinates B g} [R : T.Presentation]
  {Q : GKCoordinates B p} [S : Q.Presentation]
  {L : GKCoordinates B l} [D : L.Presentation]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

/-- For the connected inducing group the parabolic identity already
implies equivariance under the algebraic group. -/
theorem intertwines_of_parabolic (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (hi : p.incl.comp Q.inclusion = T.inclusion)
    (X : Representations.{0} T) (Z : Representations.{0} Q)
    (f : X.V →ₗ[ℂ] Z.V)
    (hf : ∀ (x : p) w, f (X.action (x : g) w) = Z.action x (f w)) :
    IntertwinesRestriction p.incl LinearMap.id X Z f := by
  refine ⟨hf,?_⟩
  letI := X.coaction
  letI := Z.coaction
  symm
  apply colinear_of_lieIntertwining_of_connected R.separates hc f
  intro t w
  change f (TauCeti.Comodule.coactComponent (tangentFunctional B t) w) =
    TauCeti.Comodule.coactComponent (tangentFunctional B t) (f w)
  rw [← X.differential t,← Z.differential t,← hi]
  exact hf (Q.inclusion t) w

/-- A coefficient whose Lie action factors through the Levi is a
quotient, on restriction to the parabolic, of a rational ambient module. -/
theorem exists_parabolic_surjection (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (hi : p.incl.comp Q.inclusion = T.inclusion)
    (hi' : l.incl.comp L.inclusion = T.inclusion)
    (hd : IsCompl p.toSubmodule m.toSubmodule)
    (r : p →ₗ⁅ℂ⁆ l) (h : l ≤ p)
    (hr : ∀ x : l, r (LieSubalgebra.inclusion h x) = x)
    (hn : ∀ (x : l) (y : m), ⁅(x : g), (y : g)⁆ ∈ m)
    (Z : Representations.{0} Q)
    (hf : ∀ x, Z.action (LieSubalgebra.inclusion h (r x)) = Z.action x) :
    ∃ (X : Representations.{0} T) (f : X.V →ₗ[ℂ] Z.V),
      IntertwinesRestriction p.incl LinearMap.id X Z f ∧ Function.Surjective f := by
  let j := LieSubalgebra.inclusion h
  have hj : j.comp L.inclusion = Q.inclusion := by
    refine DFunLike.ext _ _ fun t ↦ Subtype.ext ?_
    exact (DFunLike.congr_fun hi' t).trans (DFunLike.congr_fun hi t).symm
  let Y := Representations.inflate j hj (GKCoordinates.inclusion_adjoint L Q hc j hj) Z
  let X := RationalInduction.pairModule l T L Y R.preservesBracket
    (GKCoordinates.inclusion_adjoint L T hc l.incl hi') hi' R.adjoint_differential
  obtain ⟨f,he,hg⟩ := ParabolicPBW.exists_levi_counit hd r h hr hn
    (Z.action.comp j) Z.action hf
  refine ⟨X,f,intertwines_of_parabolic hc hi X Z f he,?_⟩
  exact fun v ↦ ⟨compactLieInducedGenerator l (Z.action.comp j) v,hg v⟩

end RationalCoinduction

end ClassicalFPP
