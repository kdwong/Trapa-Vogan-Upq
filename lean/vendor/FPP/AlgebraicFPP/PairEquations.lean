import SharedGK.ParabolicPairs.InductionPairs
import SharedGK.RationalRepresentations.Points

/-! The adjoint equations in arbitrary coordinates of an ABPTV pair. -/
noncomputable section
open WithConv Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups LieAlgebra
open scoped Classical TensorProduct RingTheory.LinearMap
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule
variable {A B g : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]

open private ClassicalFPP.conjugateIdentityDerivation from ClassicalFPP.PointTangentConjugation

theorem conjugate_functional (p : WithConv (A →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ A)
    (a : A) : tangentFunctional A (conjugateTangent p D) a =
      tangentFunctional A D (pointConjugation p a) := by
  letI : Algebra A ℂ := counitAlgebra ℂ A
  let e := identityDerivationEquivLeftInvariant ℂ A
  have h := e.symm_apply_apply (ClassicalFPP.conjugateIdentityDerivation p (e.symm D))
  exact congrArg (fun f : Derivation ℂ A ℂ ↦ f a) h

/-- Tangent maps commute with conjugation. -/
theorem conjugate_tangent_map (f : A →ₐc[ℂ] B) (hB : AlgebraicPointsSeparate B)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ B) :
    coordinateTangentMap f (conjugateTangent p D) =
      conjugateTangent (pointPullback f p) (coordinateTangentMap f D) := by
  apply tangentFunctional_injective
  ext a
  rw [coordinateTangentMap_functional,LinearMap.comp_apply,conjugate_functional,
    conjugate_functional,coordinateTangentMap_functional,LinearMap.comp_apply]
  apply congrArg (tangentFunctional B D)
  apply hB
  intro q
  let r : WithConv (B →ₐ[ℂ] ℂ) := toConv q
  have e := point_comp_pointConjugation p r
  have e' := congrArg (pointPullback (F := ℂ) f) e
  rw [map_mul,map_mul,map_inv,← point_comp_pointConjugation] at e'
  exact congrArg (fun t : WithConv (A →ₐ[ℂ] ℂ) ↦ t.ofConv a) e'

namespace GKCoordinates.Presentation
variable {P : GKCoordinates A g} (R : P.Presentation)
include R

theorem equivariance (p : WithConv (A →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ A) :
    atPoint p.ofConv P.adjoint (P.inclusion D) = P.inclusion (conjugateTangent p D) := by
  let m := (pointPullback (F := ℂ) R.coord.toBialgHom).comp (ABPTV.points R.pair.group)
  obtain ⟨k,rfl⟩ : ∃ k, m k = p := by
    obtain ⟨k,hk⟩ := R.point_surjective p.ofConv
    exact ⟨k,WithConv.ext hk⟩
  obtain ⟨d,rfl⟩ := R.onto D
  obtain ⟨b,hb,he⟩ := R.pair.equivariant k d
  have ht : R.tangent b = conjugateTangent (m k) (R.tangent d) := by
    apply tangentFunctional_injective
    ext a
    rw [conjugate_functional,← R.differential,← R.differential,LinearMap.comp_apply,
      LinearMap.comp_apply]
    obtain ⟨a',ha',he'⟩ := hb (R.coord a)
    have h : a' = R.coord (pointConjugation (m k) a) := by
      apply R.pair.group.separates
      intro x
      rw [ha']
      have h' := point_comp_pointConjugation (m k) (m x)
      rw [← map_mul,← map_inv,← map_mul] at h'
      exact congrArg (fun t : WithConv (A →ₐ[ℂ] ℂ) ↦ t.ofConv a) h'.symm
    rw [h] at he'
    exact he'.symm
  change atPoint (R.point k) P.adjoint (P.inclusion _) = _
  rw [← ht,R.adjoint,R.embedding,R.embedding,he]

end GKCoordinates.Presentation
end ClassicalFPP
