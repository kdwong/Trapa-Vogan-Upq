import AlgebraicFPP.ParabolicLieCounit
import Upq.Aq.RootGrading

/-! # A Levi-equivariant section of normalized coinduction -/

noncomputable section
open Langlands.RealCoveringGroups
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
namespace Parabolic
variable (P : Parabolic G J)
attribute [local instance] AlgHom.convGroup

def realized : Realized P.layout G P.B :=
  ⟨P.N.compact.coordinate,P.leviPresentation.separates,P.onto,P.ideal⟩

theorem tangent_inclusion (D : AlgebraicGroupLieAlgebra ℂ P.B) :
    (P.pair.inclusion D).val = (P.realized.levi.inclusion D).val := by
  change (P.levi.incl.comp P.pair.inclusion) D =
    G.pair.inclusion (coordinateTangentMap P.N.compact.coordinate D)
  rw [P.levi_inclusion,P.N.compact.inclusion_eq,LieHom.comp_apply]
  apply congrArg G.pair.inclusion
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional,P.N.compact.tangent_eq]

theorem normal (x : P.levi) (y : P.opposite) : ⁅x.val,y.val⁆ ∈ P.opposite := by
  rw [P.opposite_iff,G.coords.lie.map_lie,LieRing.of_associative_ring_bracket]
  have hx : P.layout.supported Eq (G.coords.lie x.val) := (P.levi_entries _).mp x.property
  have hy := (P.opposite_iff _).mp y.property
  have ha : P.layout.supported (· > ·) (G.coords.lie x.val * G.coords.lie y.val) :=
    hx.comp hy fun h k ↦ h.symm ▸ k
  have hb : P.layout.supported (· > ·) (G.coords.lie y.val * G.coords.lie x.val) :=
    hy.comp hx fun h k ↦ k ▸ h
  intro i j h
  rw [Matrix.sub_apply,ha i j h,hb i j h,sub_zero]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 650000 in
/-- Extension by zero on the augmentation ideal of the opposite nilradical. -/
theorem lift_exists (Z : Representations.{0} P.pair) :
    ∃ σ : Z.V →ₗ[ℂ] (P.N.normalizedCoinductionFunctor.obj Z).V, (∀ v, P.ev Z (σ v) = v) ∧
      ∀ (x : P.levi) v, (P.N.normalizedCoinductionFunctor.obj Z).action x.val (σ v) =
        σ ((P.N.normalizedInflationFunctor.obj Z).action (P.into x) v) := by
  let := finiteTangent P.pair
  let U := P.N.normalizedInflationFunctor.obj Z
  have hi : P.into.comp P.pair.inclusion = P.N.parabolicPair.inclusion :=
    DFunLike.ext _ _ fun t ↦ Subtype.ext
      (DFunLike.congr_fun (P.levi_inclusion.trans P.N.parabolic_inclusion.symm) t)
  let Y := Representations.inflate P.into hi
    (GKCoordinates.inclusion_adjoint P.pair P.N.parabolicPair P.realized.connected P.into hi) U
  let X := RationalInduction.pairModule P.levi P.N.ambientPair P.pair Y P.N.ambient_bracket
    P.levi_adjoint P.levi_inclusion P.N.ambientPresentation.adjoint_differential
  obtain ⟨f,hf,hj⟩ := ParabolicPBW.exists_levi_counit P.isCompl P.N.projection P.levi_le
    P.project_into P.normal (U.action.comp P.into) U.action
    (fun x ↦ LinearMap.ext (P.normalized_project Z x))
  have h := RationalCoinduction.intertwines_of_parabolic P.realized.connected
    P.N.parabolic_inclusion X U f hf
  obtain ⟨F,⟨hF,he⟩,_⟩ := (RationalCoinduction.evaluation_isCounit.{0,0,0}
    P.N.parabolic U P.N.ambient_bracket).2 X f h
  let j := compactLieInducedGenerator P.levi Y.action
  refine ⟨F.comp j,fun v ↦ (LinearMap.congr_fun he (j v)).trans (hj v),?_⟩
  exact fun x v ↦ (hF.1 x.val (j v)).symm.trans
    (congrArg F (compactLieInducedGenerator_intertwines P.levi Y.action x v))

end Parabolic
end Upq.Aq
end
