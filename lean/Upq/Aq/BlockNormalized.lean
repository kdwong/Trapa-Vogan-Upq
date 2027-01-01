import Upq.Aq.BlockProjection

/-! # The normalized induction functor for a block parabolic -/

noncomputable section
open ClassicalFPP CategoryTheory TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.UnitaryMatrixCoordinates
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  (Q : G.coords.BlockInductionCoordinates d B H)

theorem radical_compatible :
    Q.parabolicPair.Compatible Q.radicalCoaction Q.radicalAction := by
  refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_,?_⟩
  · intro Y
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [Q.radical_bracket]
    have e : (Q.parabolicPair.inclusion Y : G.g) = Q.ambientPair.inclusion Y :=
      DFunLike.congr_fun Q.parabolic_inclusion.1 Y
    rw [e,← Q.ambientPairPresentation.adjoint_differential]
    have h := LinearMap.congr_fun Q.radical_adjoint v
    rw [LinearMap.comp_apply,LinearMap.comp_apply] at h
    change LinearMap.tensorComponent (tangentFunctional B Y)
      (Q.ambientPair.adjoint.coact (Q.radical.incl.toLinearMap v)) = _
    rw [← h,LinearMap.tensorComponent_map,LinearMap.comp_id]
    rfl
  let _ := Q.parabolicPair.adjoint
  let _ := Q.radicalCoaction
  let _ := tensor ℂ B Q.parabolic Q.radical
  let F := TensorProduct.lift Q.radicalAction.toLinearMap
  refine ⟨⟨F,?_⟩,rfl⟩
  apply colinear_of_algebraicPoints Q.ambientPairPresentation.separates
  intro k t
  have e : F.comp (atPoint k (tensor ℂ B Q.parabolic Q.radical)) =
      (atPoint k Q.radicalCoaction).comp F := by
    apply TensorProduct.ext'
    intro x v
    simp only [LinearMap.comp_apply,atPoint_tensor k Q.parabolicPair.adjoint
      Q.radicalCoaction,F,TensorProduct.lift.tmul,LieHom.coe_toLinearMap]
    apply Subtype.ext
    rw [radical_point,Q.radical_bracket,Q.radical_bracket,
      atPoint_lie _ _ Q.ambientPairPresentation.preservesBracket,radical_point]
    have h : (atPoint k Q.parabolicPair.adjoint x : G.g) =
        atPoint k Q.ambientPair.adjoint x.val := Q.parabolic_inclusion.point k _
    rw [h]
  exact LinearMap.congr_fun e t

def radicalModule : Representations.{0} Q.parabolicPair :=
  ofCoefficients (ModuleCat.of ℂ Q.radical) Q.radicalAction Q.radicalCoaction
    (radical_compatible Q)

/-- FPP normalized induction with projection given by retaining the
diagonal blocks. The determinant is taken on the actual nilradical. -/
def normalized : SectionFour.RelativeNormalizedInductionData G.pair Q.leviPair where
  parabolic := Q.parabolic
  ambientPair := Q.ambientPair
  compact := (stage Q).compact
  parabolicPair := Q.parabolicPair
  parabolic_inclusion := Q.parabolic_inclusion.1
  parabolic_adjoint := Q.parabolic_inclusion.2
  projection := Q.projection
  projection_inclusion := projection_inclusion Q
  projection_adjoint := projection_adjoint Q
  radical := radicalModule Q
  radical_finite := Q.radical_finite
  radicalEmbedding := Q.radical.incl.toLinearMap
  radical_injective := Subtype.val_injective
  radical_range := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      have hv : v.val ∈ Q.parabolic :=
        (Q.parabolic_entries _).mpr fun i j h ↦ (Q.radical_entries _).mp v.property i j
          (not_lt.mpr h.le)
      exact ⟨⟨_,hv⟩,(is_radical Q _).mp v.property,rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨⟨_,(is_radical Q v).mpr hv⟩,rfl⟩
  radical_adjoint := by
    unfold Representations.coact radicalModule
    rw [coaction_ofCoefficients]
    exact Q.radical_adjoint
  radical_action := Q.radical_bracket
  ambient_bracket := Q.ambientPairPresentation.preservesBracket

end Upq.Aq.BlockInduction
end
