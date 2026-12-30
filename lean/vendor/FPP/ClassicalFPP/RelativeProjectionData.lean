import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.AdjointPairAction
import ClassicalFPP.PairSubquotients
import ClassicalFPP.ParabolicInflation

noncomputable section
open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
universe u

private theorem stableKernel_inclusion_range
    {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates B g} [P.Presentation] {X Y : Representations P} {f : X.V →ₗ[ℂ] Y.V}
    (hf : X.Intertwines Y f) :
    LinearMap.range (Representations.stableKernel hf).inclusion = LinearMap.ker f := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact v.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Construct normalized relative induction from a rational Levi retraction
and its adjoint kernel, with the inherited compact action. -/
def relativeDataOfProjection {A B g l : Type u}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates A g) [P.Presentation] (K : GKCoordinates B l) [K.Presentation]
    (O : GKCoordinates B g) [O.Presentation] (r : GKCoordinates.CompactRestriction P O)
    (S : LieSubalgebra ℂ g) (Q : GKCoordinates B S) [Q.Presentation]
    (hi : S.incl.comp Q.inclusion = O.inclusion)
    (ha : (S.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      O.adjoint.coact.comp S.incl.toLinearMap)
    (p : S →ₗ⁅ℂ⁆ l) (hpi : p.comp Q.inclusion = K.inclusion)
    (hpa : (p.toLinearMap.rTensor B).comp Q.adjoint.coact =
      K.adjoint.coact.comp p.toLinearMap)
    (ho : EnvelopingCoaction.PreservesBracket O.adjoint)
    (hq : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hdq : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (Q.adjoint.coact x) =
      ⁅Q.inclusion D, x⁆)
    (hk : EnvelopingCoaction.PreservesBracket K.adjoint)
    (hdk : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (K.adjoint.coact x) =
      ⁅K.inclusion D, x⁆) : RelativeNormalizedInductionData P K := by
  let X := Representations.adjointModule Q hq hdq
  letI : FiniteDimensional ℂ X.V := inferInstanceAs (FiniteDimensional ℂ S)
  let Y := Representations.inflate p hpi hpa (Representations.adjointModule K hk hdk)
  have hf : X.Intertwines Y p.toLinearMap := by
    refine ⟨fun x v ↦ p.map_lie x v, ?_⟩
    unfold X Y Representations.coact
    rw [Representations.inflate_coaction, Representations.adjointModule_coaction,
      Representations.adjointModule_coaction]
    exact hpa.symm
  let N := Representations.stableKernel hf
  let R := N.asGK
  let j : R.V →ₗ[ℂ] g := S.incl.toLinearMap.comp N.inclusion
  refine
    { parabolic := S
      ambientPair := O
      compact := r
      parabolicPair := Q
      parabolic_inclusion := hi
      parabolic_adjoint := ha
      projection := p
      projection_inclusion := hpi
      projection_adjoint := hpa
      radical := R
      radical_finite := ?_
      radicalEmbedding := j
      radical_injective := fun _ _ h ↦ Subtype.val_injective (Subtype.val_injective h)
      radical_range := ?_
      radical_adjoint := ?_
      radical_action := ?_
      ambient_bracket := ho }
  · exact FiniteDimensional.of_injective N.inclusion Subtype.val_injective
  · change LinearMap.range (S.incl.toLinearMap.comp N.inclusion) = _
    rw [LinearMap.range_comp, stableKernel_inclusion_range hf]
    rfl
  · letI := R.coaction
    letI := Q.adjoint
    letI := O.adjoint
    let f : TauCeti.Comodule.Hom ℂ B R.V S := by
      refine ⟨N.inclusion, ?_⟩
      have e := N.inclusion_intertwines.2.symm
      unfold X Representations.coact at e
      rw [Representations.adjointModule_coaction] at e
      exact e
    let k : TauCeti.Comodule.Hom ℂ B S g := ⟨S.incl.toLinearMap, ha⟩
    exact (k.comp f).map_coact
  · intro x v
    exact congrArg (fun y : S ↦ (y : g)) (N.inclusion_intertwines.1 x v)

end ClassicalFPP.SectionFour
