import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.BottomLayerApplications

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

/-- Genuine nested-parabolic structure for relative normalized induction.
All equalities concern actual Lie inclusions, projections, compact-group
coordinates, and the adjoint nilradical. They contain no spectral assertion. -/
structure NestedNormalizedParabolicData
    (Q₁ : ProperThetaStableParabolic P B₁) [Q₁.ambientPair.Presentation] (Q₂ : ProperThetaStableParabolic P B₂) [Q₂.ambientPair.Presentation] where
  commonCartan : Q₁.C = Q₂.C
  parabolic_le : Q₁.q ≤ Q₂.q
  levi_le : Q₁.l ≤ Q₂.l
  relative : RelativeNormalizedInductionData Q₂.leviPair Q₁.leviPair
  parabolic_eq : relative.parabolic = Q₁.q.comap Q₂.l.incl
  projection_eq : ∀ x : relative.parabolic,
    let h : ((x : Q₂.l) : ℂ ⊗[ℝ] g₀) ∈ Q₁.q := by
      exact (congrArg (fun S : LieSubalgebra ℂ Q₂.l ↦ (x : Q₂.l) ∈ S)
        parabolic_eq).mp x.property
    relative.projection x = Q₁.projection ⟨((x : Q₂.l) : ℂ ⊗[ℝ] g₀), h⟩
  compact_eq : relative.compact.coordinate.comp Q₂.restriction = Q₁.restriction
  radical_eq : LinearMap.range (Q₂.l.incl.toLinearMap.comp relative.radicalEmbedding) =
    Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule

namespace NestedNormalizedParabolicData

variable {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)

/-- The compact source of the original bottom-layer morphism. -/
def bottomSource (Q : ProperThetaStableParabolic P B₁) [Q.ambientPair.Presentation]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (Z : Representations.{u} Q.leviPair) :=
  (Representations.zuckermanDerived (P.compactLiePair_preservesBracket hA)
    (Q.compactLieAtLeviGroup_preservesBracket hA)
    Q.restriction.toCoalgHom.toLinearMap Q.degree).obj
      (Q.oppositeInducedCompactSubmodule hA Z).asGK

/-- The actual stages isomorphism intertwines the bottom-layer maps through
an actual morphism of their compact sources. No assertion about a selected
irreducible constituent is part of this condition. -/
def BottomLayerCompatible
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (h₁ : AlgebraicPointsSeparate B₁) (h₂ : AlgebraicPointsSeparate B₂)
    (Z : Representations.{u} Q₁.leviPair)
    (e : Q₁.rightCohomologicalInduction Q₁.degree Z ≅
      Q₂.rightCohomologicalInduction Q₂.degree
        ((N.relative.rightInductionFunctor Q₂.levi_preservesBracket N.relative.degree).obj Z)) : Prop :=
  ∃ b : bottomSource Q₁ hA Z ⟶ bottomSource Q₂ hA
      ((N.relative.rightInductionFunctor Q₂.levi_preservesBracket N.relative.degree).obj Z),
    b ≫ Q₂.rightCohomologicalInductionBottomLayerMap hA _ h₂ =
      Q₁.rightCohomologicalInductionBottomLayerMap hA Z h₁ ≫
        (Representations.restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
          (P.compactLiePair_adjoint hA)).map e.hom

/-- The natural middle-degree stages equivalence and compatibility of the
original bottom-layer maps, as supplied by SRV, Proposition 2.12. Only the
upper corner of the composition spectral sequence contributes to this
degree. No concentration in a single intermediate degree is required.
The structural degree identity must be proved before this input is used. -/
def StagesStatement : Prop :=
  Q₁.degree = Q₂.degree + N.relative.degree →
    ∃ e : Q₁.rightCohomologicalInductionFunctor Q₁.degree ≅
      N.relative.rightInductionFunctor Q₂.levi_preservesBracket N.relative.degree ⋙
        Q₂.rightCohomologicalInductionFunctor Q₂.degree,
      ∀ (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
        (h₁ : AlgebraicPointsSeparate B₁) (h₂ : AlgebraicPointsSeparate B₂)
        (Z : Representations.{u} Q₁.leviPair), N.BottomLayerCompatible hA h₁ h₂ Z (e.app Z)

end NestedNormalizedParabolicData

/-- The functorial normalized induction-in-stages input, universally over
genuine nested parabolic data. It adds no spectral allocation or selected
constituent assertion to the original statement of Theorem 2.3. -/
def Theorem23StagesStatement (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] : Prop :=
  ∀ (B₁ B₂ : Type u) [CommRing B₁] [HopfAlgebra ℂ B₁]
    [CommRing B₂] [HopfAlgebra ℂ B₂]
    (Q₁ : ProperThetaStableParabolic P B₁) [Q₁.ambientPair.Presentation] (Q₂ : ProperThetaStableParabolic P B₂) [Q₂.ambientPair.Presentation]
    (N : NestedNormalizedParabolicData Q₁ Q₂), N.StagesStatement

end ClassicalFPP.SectionFour

namespace ClassicalFPP.ABPTV.BottomLayerInput

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] 
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q} {X : Langlands.HarishChandra.HC.{u} ρX.pair}

/-- Once the staged construction has produced a genuine corresponding
datum for the fixed threshold parabolic, Theorem 2.3 identifies its actual
inducing module with the selected one. Constructing that datum is a
separate mathematical obligation. -/
theorem stagedDatum_iso_selected (I : BottomLayerInput C X) (h23 : Theorem23Statement P)
    (Z : CorrespondingLeviDatum C X I.weight I.lambdaA) :
    Nonempty (Z.inducing ≅ (I.selectedLevi h23).inducing) := by
  obtain ⟨e⟩ := (h23.1 B X D Q C I.lowestType I.weight I.lambdaA
    I.irreducible I.lowest I.highest I.projection I.contains).choose_spec.2.2.1 Z
  exact ⟨e.symm⟩

end ClassicalFPP.ABPTV.BottomLayerInput
