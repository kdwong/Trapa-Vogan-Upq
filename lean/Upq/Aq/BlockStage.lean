import Upq.Aq.CompactCochain
import Upq.SimpleQuotient
import AlgebraicFPP.InductionStageTwist
import AlgebraicFPP.Symplectic.UnitaryInducingOrientations

/-! # Relative cochains for the compact types of a selected constituent -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : G.coords.BlockInductionCoordinates d B D)

open TauCeti.Comodule RationalComodule

/-- The induction stage of the block parabolic. -/
def stage : InductionStage G.pair B where
  parabolic := Q.parabolic
  ambientPair := Q.ambientPair
  ambientPresentation := Q.ambientPairPresentation
  compact := {
    coordinate := Q.restriction
    tangent := Q.ambient_restriction.1.choose
    inclusion_eq := Q.ambient_restriction.1.choose_spec.2.symm
    tangent_eq := fun x ↦ (Q.ambient_restriction.1.choose_spec.1 x).symm
    adjoint_eq := by rw [Q.ambient_restriction.2]; rfl }
  parabolicPair := Q.parabolicPair
  parabolicPresentation := Q.parabolicPairPresentation
  parabolic_inclusion := Q.parabolic_inclusion.1
  parabolic_adjoint := Q.parabolic_inclusion.2

local notation "I" => stage (G := G) Q

theorem occurrence {X Y N : Representations.{0} G.pair} {μ : Dominant p q}
    {i : N.V →ₗ[ℂ] Y.V} {f : N.V →ₗ[ℂ] X.V}
    (hi : N.Intertwines Y i) (hf : N.Intertwines X f)
    (hin : Function.Injective i) (hs : Function.Surjective f)
    (ho : G.Occurs X μ) : G.Occurs Y μ := by
  let := N.coaction
  let := Y.coaction
  let := (G.rep μ).action
  obtain ⟨b,hb⟩ := UnitaryPair.occurs_of_surjective hf hs ho
  refine ⟨(toComoduleHom hi).comp b,fun h ↦ hb ?_⟩
  exact LinearMap.ext fun v ↦ hin ((LinearMap.congr_fun h v).trans (map_zero i).symm)

theorem selected_cochain {X : Representations.{0} G.pair} {μ : Dominant p q}
    (h : Q.Selects X) (ho : G.Occurs X μ) :
    ∃ (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
      (T : Representations.{0} (Rows.pair G)),
      Q.IsPrincipalSeries Z ∧ Q.IsNormalizedInflation Z U ∧ Rows.Realizes G (G.rep μ) T ∧
      CompactRelative.Admits (I).restrictedCompactPair (I).compactLeviImage
        (restrictCompact (I).compactLieRestriction T)
        ((I).restrictAmbientToCompact.obj ((I).coinduction.obj U)) d.inductionDegree := by
  obtain ⟨Z,Y,N,i,f,hZ,⟨U,M,hU,hM,hY⟩,hi,hf,hin,hs⟩ := h
  have hy := occurrence hi hf hin hs ho
  obtain ⟨e⟩ := IsCoinduced.nonempty_iso hM ((I).isCoinduced U) (Iso.refl _)
  obtain ⟨a⟩ := isDerivedZuckerman_nonempty_iso G.algebraic.preservesBracket
    Q.ambientPairPresentation.preservesBracket _ hY
  have E : Y ≅ (I).induced d.inductionDegree U := a ≪≫ ((I).derived d.inductionDegree).mapIso e
  obtain ⟨T,hT,hC⟩ := CompactRelative.cochain (G := G) (I) (U := U) E hy
  exact ⟨Z,U,T,hZ,hU,hT,hC⟩

end Upq.Aq.BlockInduction
