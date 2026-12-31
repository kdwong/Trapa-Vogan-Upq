import Upq.Aq.MatrixStage
import AlgebraicFPP.Symplectic.ClosedRestrictionSquare
import ClassicalFPP.DerivedZuckermanStages

/-! # Restriction from the compact Levi to the compact subgroup of a refinement -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing
open UnitaryMatrixCoordinates ABPTV
variable {p q r s : ℕ} {A B I : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {P : Parabolic H A} {Q : Parabolic H B} {R : Parabolic G I}
  {k : Fin B.length} {u : Within Q.layout k p q}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Compatible
variable (h : Compatible P Q R u)

def outerMap : Q.B →ₐc[ℂ] P.B := h.compact.choose
def innerMap : R.B →ₐc[ℂ] P.B := h.compact.choose_spec.choose

theorem outer_entry (z : ℂ ⊗[ℝ] H.A₀) :
    h.outerMap (Q.N.compact.coordinate z) = P.N.compact.coordinate z :=
  h.compact.choose_spec.choose_spec.1 _

theorem inner_entry (i j : Fin (p+q)) :
    h.innerMap (R.N.compact.coordinate (G.coords.compactCoordinateMatrix i j)) =
      P.N.compact.coordinate (H.coords.compactCoordinateMatrix (u.idx i) (u.idx j)) :=
  h.compact.choose_spec.choose_spec.2.1 _ _

theorem onto : Function.Surjective h.outerMap := by
  intro x
  obtain ⟨a,rfl⟩ := P.onto x
  exact ⟨_,h.outer_entry a⟩

theorem composite : h.outerMap.toCoalgHom.toLinearMap.comp
    Q.N.compact.coordinate.toCoalgHom.toLinearMap = P.N.compact.coordinate.toCoalgHom.toLinearMap :=
  LinearMap.ext h.outer_entry

theorem tangent_eq (D : AlgebraicGroupLieAlgebra ℂ P.B) :
    Q.N.ambientPair.inclusion (coordinateTangentMap h.outerMap D) = P.N.ambientPair.inclusion D := by
  rw [Q.N.compact.inclusion_eq,P.N.compact.inclusion_eq,LieHom.comp_apply,LieHom.comp_apply]
  apply congrArg H.pair.inclusion
  apply tangentFunctional_injective
  rw [← Q.N.compact.tangent_eq,← P.N.compact.tangent_eq,
    coordinateTangentMap_functional,LinearMap.comp_assoc,h.composite]

def ambient : Q.N.ambientPair.CompactRestriction P.N.ambientPair where
  coordinate := h.outerMap
  tangent := coordinateTangentMap h.outerMap
  inclusion_eq := DFunLike.ext _ _ fun D ↦ (h.tangent_eq D).symm
  tangent_eq D := (coordinateTangentMap_functional _ D).symm
  adjoint_eq := by
    rw [Q.N.compact.adjoint_eq,P.N.compact.adjoint_eq,← LinearMap.comp_assoc,← LinearMap.lTensor_comp,h.composite]

theorem restriction : PairCompactRestriction Q.N.ambientPair P.N.ambientPair h.outerMap :=
  ⟨⟨_,coordinateTangentMap_functional h.outerMap,h.ambient.inclusion_eq.symm⟩,
    TauCeti.Comodule.ext h.ambient.adjoint_eq⟩

def outerPair := compactPullback Q.N.parabolicPair h.outerMap

instance outerPresentation : h.outerPair.Presentation :=
  closedPresentation Q.N.parabolicPair P.leviPresentation h.outerMap h.onto

def onOuter : Q.N.parabolicPair.CompactRestriction h.outerPair :=
  compactPullbackMap _ _

theorem inclusion : PairLieInclusion h.outerPair P.N.ambientPair Q.N.parabolic.incl :=
  restrict_inclusion h.restriction (compactPullback_restrict _ _)
    ⟨Q.N.parabolic_inclusion,Q.N.parabolic_adjoint⟩

include h in
theorem finer : P.N.parabolic ≤ Q.N.parabolic := fun x hx ↦ ((h.upper x).mp hx).1

theorem nested : PairLieInclusion P.N.parabolicPair h.outerPair (LieSubalgebra.inclusion h.finer) :=
  inclusion_nested h.finer ⟨P.N.parabolic_inclusion,P.N.parabolic_adjoint⟩ h.inclusion

end Compatible
end Upq.Aq.Nest
end
