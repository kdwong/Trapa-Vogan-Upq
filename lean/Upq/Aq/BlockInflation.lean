import Upq.Aq.BlockNormalized

/-! # The determinant normalization and its action on the inducing module -/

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

local notation "N" => normalized Q
abbrev inflater := (N).normalizedInflationFunctor

local instance : FiniteDimensional ℂ (radicalModule Q).V := Q.radical_finite

theorem determinant : ((N).determinant.value : B) = Q.determinantCharacter := by
  unfold SectionFour.RelativeNormalizedInductionData.determinant
  rw [pairDeterminantCharacter_one_value]
  change GKCoordinates.determinantCoefficient (radicalModule Q).coaction = _
  unfold radicalModule
  rw [coaction_ofCoefficients]
  rfl

variable (Z : Representations.{0} Q.leviPair)

theorem inflation_action (x : Q.parabolic) (v : Z.V) :
    ((inflater Q).obj Z).action x v =
      Z.action (Q.projection x) v + LinearMap.trace ℂ Q.radical (Q.radicalAction x) • v := by
  have h := pairCharacterTwist_action (N).determinant
    ((restrictLieFunctor (N).projection (N).projection_inclusion (N).projection_adjoint).obj Z)
      x v
  unfold SectionFour.RelativeNormalizedInductionData.determinant at h
  rw [pairDeterminantCharacter_one_apply] at h
  exact h

theorem inflation_compact : ((inflater Q).obj Z).coact =
    (RationalComodule.shift Z.V Q.determinantCharacter).comp Z.coact := by
  rw [(N).normalizedInflationFunctor_coact,determinant]

theorem inflation :
    Q.IsNormalizedInflation Z ((inflater Q).obj Z) := by
  refine ⟨LinearEquiv.refl ℂ Z.V,inflation_action Q Z,?_⟩
  rw [inflation_compact]
  exact LinearMap.comp_id _

theorem inflation_iso {U : Representations.{0} Q.parabolicPair}
    (h : Q.IsNormalizedInflation Z U) : Nonempty (((inflater Q).obj Z) ≅ U) := by
  obtain ⟨e,he,ha⟩ := h
  refine ⟨isoOfLinearEquiv e ⟨fun x v ↦ ?_,?_⟩⟩
  · rw [inflation_action]
    exact (he x v).symm
  apply LinearMap.ext
  intro (v : Z.V)
  change U.coact (e v) = TensorProduct.map e.toLinearMap LinearMap.id (((inflater Q).obj Z).coact v)
  rw [inflation_compact]
  change U.coact (e v) = TensorProduct.map e.toLinearMap LinearMap.id
    (TensorProduct.map LinearMap.id ((LinearMap.mul ℂ B).flip Q.determinantCharacter) (Z.coact v))
  rw [TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
  exact LinearMap.congr_fun ha v

end Upq.Aq.BlockInduction
end
