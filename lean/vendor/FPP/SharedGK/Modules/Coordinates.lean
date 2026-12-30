import SharedGK.RationalRepresentations.ComplexPoints
import Mathlib.RingTheory.Bialgebra.Equiv
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-! Coordinate presentations of Harish–Chandra pairs. -/

noncomputable section

open Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Infinitesimal inclusion and adjoint coaction in coordinates. -/
structure GKCoordinates (A g : Type*) [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] where
  inclusion : AlgebraicGroupLieAlgebra ℂ A →ₗ⁅ℂ⁆ g
  adjoint : TauCeti.Comodule ℂ A g

variable {A g V W : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

namespace GKCoordinates

/-- The two equations used for calculations with coactions. -/
def Equations (P : GKCoordinates A g) (c : TauCeti.Comodule ℂ A V)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  letI := c
  letI := P.adjoint
  letI := tensor ℂ A g V
  (∀ Y, σ (P.inclusion Y) = coactComponent (tangentFunctional A Y)) ∧
  ∃ f : Hom ℂ A (g ⊗[ℂ] V) V, f.toLinearMap = TensorProduct.lift σ.toLinearMap

/-- An identification with an algebraic Harish–Chandra pair. The coordinate
isomorphism allows a concrete Hopf algebra in any universe. -/
structure Presentation (P : GKCoordinates A g) where
  K : Type
  [grp : Group K]
  pair : HarishChandraPair K g
  coord : A ≃ₐc[ℂ] pair.group.Coord
  tangent : pair.group.Lie → AlgebraicGroupLieAlgebra ℂ A
  onto : Function.Surjective tangent
  differential (Y : pair.group.Lie) :
    (pair.group.tangent Y).comp coord.toBialgHom.toCoalgHom.toLinearMap =
      tangentFunctional A (tangent Y)
  embedding (Y : pair.group.Lie) : P.inclusion (tangent Y) = pair.embedding Y
  adjoint (k : K) :
    atPoint ((pair.group.point k).comp coord.toBialgHom.toAlgHom) P.adjoint = pair.adjoint k

attribute [instance] Presentation.grp

namespace Presentation
variable {P : GKCoordinates A g} (R : Presentation P)

abbrev point (k : R.K) : A →ₐ[ℂ] ℂ :=
  (R.pair.group.point k).comp R.coord.toBialgHom.toAlgHom

theorem point_surjective : Function.Surjective R.point := by
  intro p
  obtain ⟨k, hk⟩ := R.pair.group.point.surjective (p.comp R.coord.symm.toBialgHom.toAlgHom)
  refine ⟨k, ?_⟩
  unfold point
  rw [hk]
  apply AlgHom.ext
  intro a
  exact congrArg p (R.coord.symm_apply_apply a)

include R in
theorem separates : AlgebraicPointsSeparate A := by
  intro x y h
  apply R.coord.injective
  exact R.pair.group.separates fun k ↦ h (R.point k)

/-- The same coaction in the coordinate ring of the given group. -/
abbrev coaction (c : TauCeti.Comodule ℂ A V) :
    TauCeti.Comodule ℂ R.pair.group.Coord V :=
  letI := c
  Corestrict R.coord.toBialgHom.toCoalgHom

abbrev action (c : TauCeti.Comodule ℂ A V) : Representation ℂ R.K V :=
  ABPTV.action R.pair.group (R.coaction c)

theorem action_apply (c : TauCeti.Comodule ℂ A V) (k : R.K) (v : V) :
    R.action c k v = atPoint (R.point k) c v := by
  change LinearMap.tensorComponent (R.pair.group.point k).toLinearMap
      (TensorProduct.map LinearMap.id R.coord.toBialgHom.toCoalgHom.toLinearMap (c.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

theorem contraction (c : TauCeti.Comodule ℂ A V) (Y : R.pair.group.Lie) :
    letI := c
    (ABPTV.asComodule (R.coaction c)).contraction (R.pair.group.tangent Y) =
      coactComponent (tangentFunctional A (R.tangent Y)) := by
  let _ := c
  apply LinearMap.ext
  intro v
  change LinearMap.tensorComponent (R.pair.group.tangent Y)
      (TensorProduct.map LinearMap.id R.coord.toBialgHom.toCoalgHom.toLinearMap (c.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply, R.differential]
  rfl

/-- Covariance and the differential of a joint action can be checked in any
coordinate presentation. -/
theorem isGKModule_iff (c : TauCeti.Comodule ℂ A V)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    IsGKModule R.pair (R.action c) σ ↔ P.Equations c σ := by
  let _ := c
  let _ := P.adjoint
  let _ := tensor ℂ A g V
  rw [isGKModule_iff_of_coaction R.pair _ σ (ABPTV.asComodule (R.coaction c)) (fun _ ↦ rfl)]
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨?_, ⟨TensorProduct.lift σ.toLinearMap, ?_⟩, rfl⟩
    · intro D
      obtain ⟨Y, rfl⟩ := R.onto D
      rw [R.embedding, ← hd Y]
      exact R.contraction c Y
    apply colinear_of_algebraicPoints R.separates
    intro p t
    obtain ⟨k, rfl⟩ := R.point_surjective p
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x v =>
      rw [atPoint_tensor _ P.adjoint c, R.adjoint k,
        TensorProduct.lift.tmul, ← R.action_apply, ← R.action_apply]
      exact (hc k x v).symm
  · rintro ⟨hd, f, hf⟩
    refine ⟨fun k x v ↦ ?_, fun Y ↦ ?_⟩
    · have e := atPoint_natural (R.point k) f.toLinearMap f.map_coact (x ⊗ₜ[ℂ] v)
      rw [atPoint_tensor _ P.adjoint c, R.adjoint k] at e
      simp only [hf, TensorProduct.lift.tmul, LieHom.coe_toLinearMap] at e
      rw [R.action_apply, R.action_apply]
      exact e
    · rw [R.contraction, ← hd, R.embedding]

end Presentation
end GKCoordinates
end ClassicalFPP
