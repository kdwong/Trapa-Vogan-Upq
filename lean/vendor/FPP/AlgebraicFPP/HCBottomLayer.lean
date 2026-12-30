import AlgebraicFPP.HCBottomLayerInput
import AlgebraicFPP.HCSelected
import ClassicalFPP.ExternalBottomLayer

/-! Lowest types, the image of the compact bottom layer, and simultaneous
comparison of invariant forms on the given Harish–Chandra objects. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  [R : P.pairCoordinates.Presentation]

/-- A realization of the selected constituent by a submodule and a quotient
of normalized middle-degree cohomological induction. -/
structure BottomLayerSubquotient (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (Z : Representations.{u} Q.leviPair) (X : HC.{u} R.pair) where
  source : Representations.{u} P.pairCoordinates
  inclusion : source ⟶ Q.rightCohomologicalInduction Q.degree Z
  quotient : source ⟶ X.obj
  injective : Function.Injective (Representations.linearMap inclusion)
  surjective : Function.Surjective (Representations.linearMap quotient)

/-- The image of the actual compact bottom-layer map in the selected
constituent, obtained by intersecting its range with the selected submodule
before passing to the quotient. -/
def BottomLayerSubquotient.bottomLayerImage {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
    {Z : Representations.{u} Q.leviPair} {X : HC.{u} R.pair} (S : BottomLayerSubquotient Q Z X)
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B) : Submodule ℂ X.obj.V :=
  let f := Representations.linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)
  ((LinearMap.range f).comap (Representations.linearMap S.inclusion)).map
    (Representations.linearMap S.quotient)

/-- The actual selected Levi datum and its lowest-type correspondence.
The infinitesimal-character clause fixes the normalization of the inducing
parameter when applying the good-range inequalities. -/
structure CorrespondingLeviDatum {D : CompactWeightData P}
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
    (X : HC.{u} R.pair) (μ lambdaA : C.Weight) extends SelectedCohomologicalDatum Q X where
  realization : BottomLayerSubquotient Q inducing X
  lowestType : LeviCompactType B
  lowestWeight : C.Weight
  lowest : C.IsLeviLowest inducing lowestType lowestWeight
  levi_lambda : C.IsLeviLambdaA lowestWeight (lambdaA - Q.rhoU.comp C.includeCompact)
  weight_shift : μ = lowestWeight + C.noncompactShift
  character_shift : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter (parameter + Q.rhoU))
  lowest_correspondence : ∀ τ ξ, C.IsLeviLowest inducing τ ξ →
    ∃ σ : CompactType A₀, D.IsHighestWeight σ (ξ + C.noncompactShift) ∧
      D.IsLowest (inCoordinates R X).coaction σ ∧
      ∃ f : τ.isotypic inducing.coaction →ₗ[ℂ] σ.isotypic (inCoordinates R X).coaction,
        Function.Injective f ∧ ∀ v, (f v : X.obj.V) ∈ realization.bottomLayerImage C.ambientPoints C.leviPoints
  lowest_inverse : ∀ σ η, D.IsLowest (inCoordinates R X).coaction σ → D.IsHighestWeight σ η →
    ∃ τ ξ, C.IsLeviLowest inducing τ ξ ∧ η = ξ + C.noncompactShift

namespace CorrespondingLeviDatum

variable {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q} {X : HC.{u} R.pair} {μ lambdaA : C.Weight}
  (Z : CorrespondingLeviDatum C X μ lambdaA)

abbrev LeviForm := Z.inducing.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint)

def HermiticityPreserved : Prop :=
  IsHermitian R X ↔ ∃ b : Z.LeviForm, b.toForm.Nondegenerate

/-- The signature inclusion is simultaneous for all dominant shifted
types and uses a single normalization of the two invariant forms. -/
def HasBottomLayerSignatures : Prop :=
  ∀ (H : InvariantHermitianForm R X) (b : Z.LeviForm),
    H.Nondegenerate → b.toForm.Nondegenerate → ∃ c : ℝ, c ≠ 0 ∧
      ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
        C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
        (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧ σ.Occurs (inCoordinates R X).coaction) ∧
        ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
          ∃ e : BottomLayerFormEmbedding b.toForm H.toForm c
            (τ.isotypic Z.inducing.coaction) (σ.isotypic (inCoordinates R X).coaction),
            ∀ v, (e.map v : X.obj.V) ∈ Z.realization.bottomLayerImage C.ambientPoints C.leviPoints

end CorrespondingLeviDatum

/-- In the full parabolic case induction in degree zero is the identity
functor and both isotypic spaces and their forms are unchanged. -/
def FullParabolicBottomLayerStatement (P : CartanPair A₀ g₀)
    [R : P.pairCoordinates.Presentation] : Prop :=
  ∀ (X : HC.{u} R.pair) (D : CompactWeightData P) (δ : CompactType A₀),
    D.IsLowest (inCoordinates R X).coaction δ →
      let Z := (𝟭 (HC.{u} R.pair)).obj X
      Z = X ∧ (IsHermitian R X ↔ IsHermitian R Z) ∧ D.IsLowest (inCoordinates R Z).coaction δ ∧
        (∀ τ : CompactType A₀, τ.isotypic (inCoordinates R Z).coaction = τ.isotypic (inCoordinates R X).coaction) ∧
        ∀ H : InvariantHermitianForm R X, ∃ b : InvariantHermitianForm R Z, b.toForm = H.toForm

theorem fullParabolic_bottomLayer (P : CartanPair A₀ g₀)
    [R : P.pairCoordinates.Presentation] : FullParabolicBottomLayerStatement P := by
  intro X D δ hδ
  exact ⟨rfl, Iff.rfl, hδ, fun _ ↦ rfl, fun H ↦ ⟨H,rfl⟩⟩

/-- The proper-parabolic clause of the bottom-layer theorem. -/
def ProperParabolicBottomLayerStatement (P : CartanPair A₀ g₀) [R : P.pairCoordinates.Presentation] : Prop :=
  ∀ (L : Type u) [CommRing L] [HopfAlgebra ℂ L]
      (X : HC.{u} R.pair)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P L) [Q.ambientPair.Presentation]
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
      (inCoordinates R X).IsIrreducible → D.IsLowest (inCoordinates R X).coaction δ → D.IsHighestWeight δ μ →
      C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
        ∃ Z : CorrespondingLeviDatum C X μ lambdaA,
          Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures ∧
          (∀ Z' : CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ Z'.inducing)) ∧
          ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
            Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z.inducing) →
            δ.Occurs Y.coaction → Nonempty (X.obj ≅ Y)

/-- The statement of Theorem 2.3 for the algebraic Cartan pairs of the
paper. For a proper parabolic containing `𝔮ₐ`, the two irreducible
modules correspond through the prescribed lowest type, and Hermitian
forms compare on every dominant shifted type. The full parabolic is
the identity case. -/
def Theorem23Statement (P : CartanPair A₀ g₀) [R : P.pairCoordinates.Presentation] : Prop :=
  ProperParabolicBottomLayerStatement P ∧ FullParabolicBottomLayerStatement P

variable {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation]

namespace BottomLayerInput

variable {C : BottomLayerCartan D Q} {X : HC.{u} R.pair}
  (I : BottomLayerInput C X) (h23 : Theorem23Statement P)

/-- The Levi datum supplied by the lowest-type correspondence. -/
def selectedLevi : CorrespondingLeviDatum C X I.weight I.lambdaA :=
  (h23.1 B X D Q C I.lowestType I.weight I.lambdaA I.irreducible I.lowest I.highest
    I.projection I.contains).choose

theorem selectedLevi_hermiticity : (I.selectedLevi h23).HermiticityPreserved :=
  (h23.1 B X D Q C I.lowestType I.weight I.lambdaA I.irreducible I.lowest I.highest
    I.projection I.contains).choose_spec.1

theorem selectedLevi_signatures : (I.selectedLevi h23).HasBottomLayerSignatures :=
  (h23.1 B X D Q C I.lowestType I.weight I.lambdaA I.irreducible I.lowest I.highest
    I.projection I.contains).choose_spec.2.1

end BottomLayerInput
end ClassicalFPP.ABPTV
