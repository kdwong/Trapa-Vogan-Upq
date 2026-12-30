import AlgebraicFPP.InductionStageCompact
import AlgebraicFPP.GradedEvaluationInjective
import ClassicalFPP.UnitaryPairDecomposition

/-! Finite compact multiplicities for induction with a scalar grading element. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace InductionStage.NegativeGrading
open RationalComodule Representations RationalCoinduction TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {I : InductionStage P B}
  (a : I.NegativeGrading) (U : Representations.{0} I.parabolicPair)
  (s : ℂ) (hs : ∀ v, U.action a.grading v = s • v)
  (hu : U.CompactAdmissible)

include hs hu

theorem coinduction_admissible : (I.coinduction.obj U).CompactAdmissible := by
  letI := R.pair.finite
  intro V _ _ _ c
  letI := c
  letI := U.coaction
  exact finite_compactHom_of_graded_coinduction I.parabolic U
    I.ambientPresentation.preservesBracket I.ambientPresentation.separates a.disjoint
    a.basis a.weight a.grading a.eigen a.negative a.tangent a.compact s hs hu V

/-- The multiplicity in every derived degree is bounded by that in
the corresponding compact relative cochain space. -/
theorem induced_admissible (n : ℕ) : (I.induced n U).CompactAdmissible := by
  letI := R.pair.finite
  intro V _ _ _ c
  let E := ⋀[ℂ]^n I.compactDirections
  letI := c
  letI := (I.induced n U).coaction
  letI := I.exteriorCompact n
  letI := corestrictRationalComodule I.compact.coordinate.toCoalgHom c
  letI := tensor ℂ B E V
  letI := (I.coinduction.obj U).coaction
  obtain ⟨f,hf⟩ := I.compact_embedding U n c
  letI : AddCommGroup (Hom ℂ B (E ⊗[ℂ] V) (I.coinduction.obj U).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ (Hom ℂ B (E ⊗[ℂ] V) (I.coinduction.obj U).V) :=
    a.coinduction_admissible U s hs hu (E ⊗[ℂ] V) inferInstance
  exact Module.Finite.of_injective f hf

end InductionStage.NegativeGrading

end ClassicalFPP
