import ClassicalFPP.UnitaryMatrixCoordinates
import ClassicalFPP.AlgebraicCohomology
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The block containing a coordinate of the defining representation. -/
def coordinateBlock (i : Fin (p + q)) : Fin d.length :=
  Sum.elim d.topBlock d.bottomBlock (finSumFinEquiv.symm i)

/-- Coordinates in the maximally split Cartan, ordered within each block. -/
abbrev SplitSlot := Σ k : Fin d.length, Fin ((d.block k).topSize + (d.block k).bottomSize)

/-- The central part of the inducing parameter on a block Levi. -/
def leviContent (k : Fin d.length) : ℝ := (d.block k).content - d.rhoRadical k

/-- The split parameter retains its assignment to an individual block. -/
def splitExponent (a : d.SplitSlot) : ℝ :=
  let b := d.block a.1
  let m := min b.topSize b.bottomSize
  if h : (a.2 : ℕ) < m then b.exponent ⟨a.2, h⟩
  else if h : b.topSize + b.bottomSize - 1 - (a.2 : ℕ) < m then
    -b.exponent ⟨b.topSize + b.bottomSize - 1 - (a.2 : ℕ), h⟩
  else 0

/-- Half the sum of the upper-triangular roots within the block. -/
def splitRho (a : d.SplitSlot) : ℝ :=
  ((((d.block a.1).topSize + (d.block a.1).bottomSize : ℕ) : ℝ) -
    1 - 2 * ((a.2 : ℕ) : ℝ)) / 2

/-- The Hermitian form in an orthonormal maximally split basis. -/
def splitGram (e : Fin (p + q) ≃ d.SplitSlot) : UnitaryMatrixLie p q :=
  fun i j ↦
    if (e i).1 = (e j).1 ∧
        ((e i).2 : ℕ) + ((e j).2 : ℕ) + 1 =
          (d.block (e i).1).topSize + (d.block (e i).1).bottomSize then
      if (e i).2.val = (e j).2.val ∧
          (d.block (e i).1).topSize < (d.block (e i).1).bottomSize then -1 else 1
    else 0

/-- The middle degree counts the compact roots in the nilradical. -/
def inductionDegree : ℕ :=
  (Finset.univ.filter fun ij : Fin p × Fin p ↦ d.topBlock ij.2 < d.topBlock ij.1).card +
    (Finset.univ.filter fun ij : Fin q × Fin q ↦ d.bottomBlock ij.2 < d.bottomBlock ij.1).card

end UnitaryBlockDatum

namespace UnitaryMatrixCoordinates

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  (C : UnitaryMatrixCoordinates F)

/-- The matrix of compact coordinate functions. -/
def compactCoordinateMatrix : Matrix (Fin (p + q)) (Fin (p + q)) (ℂ ⊗[ℝ] A₀) :=
  (Matrix.fromBlocks (fun i j ↦ C.compact.topEntry i j) 0 0
    (fun i j ↦ C.compact.bottomEntry i j)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The compact Levi is the block stabilizer, specified by its defining ideal. -/
def blockCompactIdeal (d : UnitaryBlockDatum p q) : Ideal (ℂ ⊗[ℝ] A₀) :=
  Ideal.span {f | ∃ i j, d.coordinateBlock i ≠ d.coordinateBlock j ∧
    f = C.compactCoordinateMatrix i j}

/-- Compact coordinate functions in the chosen maximally split basis. -/
def splitCompactMatrix (s : Matrix.GeneralLinearGroup (Fin (p + q)) ℂ) :
    Matrix (Fin (p + q)) (Fin (p + q)) (ℂ ⊗[ℝ] A₀) :=
  ((s⁻¹ : Matrix.GeneralLinearGroup _ ℂ) : UnitaryMatrixLie p q).map (algebraMap ℂ _) *
    C.compactCoordinateMatrix * (s : UnitaryMatrixLie p q).map (algebraMap ℂ _)

/-- The compact part of the maximally split Cartan is the diagonal
subgroup in the split basis, within the block compact Levi. -/
def splitCompactIdeal (d : UnitaryBlockDatum p q)
    (s : Matrix.GeneralLinearGroup (Fin (p + q)) ℂ) : Ideal (ℂ ⊗[ℝ] A₀) :=
  C.blockCompactIdeal d ⊔ Ideal.span {f | ∃ i j, i ≠ j ∧ f = C.splitCompactMatrix s i j}

/-- Compatibility of a Lie inclusion with the two algebraic pairs. -/
def PairLieInclusion {B h l : Type u} [CommRing B] [Bialgebra ℂ B]
    [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
    (Q : GKCoordinates B h) (R : GKCoordinates B l) (j : h →ₗ⁅ℂ⁆ l) : Prop :=
  j.comp Q.inclusion = R.inclusion ∧
    (TensorProduct.map j.toLinearMap LinearMap.id).comp Q.adjoint.coact =
      R.adjoint.coact.comp j.toLinearMap

/-- Compatibility with restriction of the compact algebraic group. -/
def PairCompactRestriction {B D h : Type u} [CommRing B] [Bialgebra ℂ B]
    [CommRing D] [Bialgebra ℂ D] [LieRing h] [LieAlgebra ℂ h]
    (Q : GKCoordinates B h) (R : GKCoordinates D h) (r : B →ₐc[ℂ] D) : Prop :=
  (∃ j : AlgebraicGroupLieAlgebra ℂ D →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ B,
    (∀ Z, tangentFunctional B (j Z) = (tangentFunctional D Z).comp r.toCoalgHom.toLinearMap) ∧
      Q.inclusion.comp j = R.inclusion) ∧
    (letI := Q.adjoint; R.adjoint = TauCeti.Comodule.Corestrict r.toCoalgHom)

/-- Matrix and algebraic-pair data for the two successive inductions in
Wong, Definition 4.7. The block Levi and its real minimal parabolic are
specified independently of the signature assertions. -/
structure BlockInductionCoordinates (d : UnitaryBlockDatum p q)
    (B D : Type u) [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D] where
  order : Fin (p + q) ≃ d.SplitSlot
  splitBasis : Matrix.GeneralLinearGroup (Fin (p + q)) ℂ
  orthonormal : (splitBasis : UnitaryMatrixLie p q).conjTranspose *
    (splitBasis : UnitaryMatrixLie p q) = 1
  hermitian : (splitBasis : UnitaryMatrixLie p q).conjTranspose *
    unitarySignatureMatrix p q * (splitBasis : UnitaryMatrixLie p q) = d.splitGram order
  support : ∀ i j, d.coordinateBlock i ≠ (order j).1 →
    (splitBasis : UnitaryMatrixLie p q) i j = 0
  parabolic : LieSubalgebra ℂ g
  levi : LieSubalgebra ℂ g
  radical : LieSubalgebra ℂ g
  borel : LieSubalgebra ℂ g
  parabolic_entries : ∀ X, X ∈ parabolic ↔ ∀ i j,
    d.coordinateBlock i < d.coordinateBlock j → C.lie X i j = 0
  levi_entries : ∀ X, X ∈ levi ↔ ∀ i j,
    d.coordinateBlock i ≠ d.coordinateBlock j → C.lie X i j = 0
  radical_entries : ∀ X, X ∈ radical ↔ ∀ i j,
    ¬ d.coordinateBlock j < d.coordinateBlock i → C.lie X i j = 0
  borel_entries : ∀ X, X ∈ borel ↔ X ∈ levi ∧ ∀ i j,
    (order j).2.val < (order i).2.val →
      ((splitBasis⁻¹ : UnitaryMatrixLie p q) * C.lie X *
        (splitBasis : UnitaryMatrixLie p q)) i j = 0
  levi_le : levi ≤ parabolic
  borel_le : borel ≤ levi
  projection : parabolic →ₗ⁅ℂ⁆ levi
  projection_entries : ∀ X i j, C.lie (projection X : g) i j =
    if d.coordinateBlock i = d.coordinateBlock j then C.lie (X : g) i j else 0
  restriction : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B
  restriction_surjective : Function.Surjective restriction
  restriction_kernel : RingHom.ker restriction.toAlgHom.toRingHom = C.blockCompactIdeal d
  cartanRestriction : B →ₐc[ℂ] D
  cartanRestriction_surjective : Function.Surjective cartanRestriction
  cartanRestriction_kernel :
    RingHom.ker (cartanRestriction.comp restriction).toAlgHom.toRingHom =
      C.splitCompactIdeal d splitBasis
  ambientPair : GKCoordinates B g
  parabolicPair : GKCoordinates B parabolic
  leviPair : GKCoordinates B levi
  splitLeviPair : GKCoordinates D levi
  borelPair : GKCoordinates D borel
  [ambientPairPresentation : ambientPair.Presentation]
  [parabolicPairPresentation : parabolicPair.Presentation]
  [leviPairPresentation : leviPair.Presentation]
  [splitLeviPairPresentation : splitLeviPair.Presentation]
  [borelPairPresentation : borelPair.Presentation]
  ambient_restriction : PairCompactRestriction P ambientPair restriction
  parabolic_inclusion : PairLieInclusion parabolicPair ambientPair parabolic.incl
  levi_inclusion : PairLieInclusion leviPair ambientPair levi.incl
  split_restriction : PairCompactRestriction leviPair splitLeviPair cartanRestriction
  borel_inclusion : PairLieInclusion borelPair splitLeviPair (LieSubalgebra.inclusion borel_le)
  [radical_finite : Module.Finite ℂ radical]
  radicalCoaction : TauCeti.Comodule ℂ B radical
  radical_adjoint : (TensorProduct.map radical.incl.toLinearMap LinearMap.id).comp
    radicalCoaction.coact = ambientPair.adjoint.coact.comp radical.incl.toLinearMap
  radicalAction : parabolic →ₗ⁅ℂ⁆ Module.End ℂ radical
  radical_bracket : ∀ X Y, (radicalAction X Y : g) = ⁅(X : g), (Y : g)⁆

attribute [instance] BlockInductionCoordinates.radical_finite
  BlockInductionCoordinates.ambientPairPresentation
  BlockInductionCoordinates.parabolicPairPresentation
  BlockInductionCoordinates.leviPairPresentation
  BlockInductionCoordinates.splitLeviPairPresentation
  BlockInductionCoordinates.borelPairPresentation

namespace BlockInductionCoordinates

variable {C} {d : UnitaryBlockDatum p q} {B D : Type u}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The compact inducing character is determined on the paired diagonal
coordinates; it is independent of the split exponents. -/
def HasInducingCharacter (W : Representations.{u} Q.borelPair) : Prop :=
  Module.finrank ℂ W.V = 1 ∧
    (∀ X v, W.action X v =
      (∑ i, ((d.leviContent (Q.order i).1 + d.splitExponent (Q.order i) +
          d.splitRho (Q.order i) : ℝ) : ℂ) *
        ((Q.splitBasis⁻¹ : UnitaryMatrixLie p q) * C.lie (X : g) *
          (Q.splitBasis : UnitaryMatrixLie p q)) i i) • v) ∧
    ∃ a : Fin (p + q) → ℤ,
      (∀ i, let b := d.block (Q.order i).1
        if (Q.order i).2.val < min b.topSize b.bottomSize then
          (a i : ℝ) = 2 * d.leviContent (Q.order i).1
        else if b.topSize ≠ b.bottomSize ∧ (Q.order i).2.val = min b.topSize b.bottomSize then
          (a i : ℝ) = d.leviContent (Q.order i).1
        else a i = 0) ∧
      ∀ (k : D →ₐ[ℂ] ℂ) v, RationalComodule.atPoint k W.coaction v =
        (∏ i, (k ((Q.cartanRestriction.comp Q.restriction)
          (C.splitCompactMatrix Q.splitBasis i i))) ^ a i) • v

/-- The block-Levi principal series is defined by the coinduction and
compact restriction adjunctions on the actual algebraic pairs. -/
def IsPrincipalSeries (Z : Representations.{u} Q.leviPair) : Prop :=
  ∃ (W : Representations.{u} Q.borelPair) (M : Representations.{u} Q.splitLeviPair)
    (e : Z.V →ₗ[ℂ] M.V), Q.HasInducingCharacter W ∧
      Representations.IsCoinduced (LieSubalgebra.inclusion Q.borel_le) W M ∧
      Representations.IsZuckerman Q.cartanRestriction.toCoalgHom.toLinearMap M Z e

/-- The determinant character of the parabolic nilradical. -/
def determinantCharacter : B :=
  letI := Q.radicalCoaction
  Matrix.det (TauCeti.Comodule.coefficientMatrix (C := B) (Module.finBasis ℂ Q.radical))

/-- Inflation followed by the nilradical determinant twist. -/
def IsNormalizedInflation (Z : Representations.{u} Q.leviPair)
    (W : Representations.{u} Q.parabolicPair) : Prop :=
  ∃ e : Z.V ≃ₗ[ℂ] W.V,
    (∀ X v, W.action X (e v) =
      e (Z.action (Q.projection X) v + LinearMap.trace ℂ Q.radical (Q.radicalAction X) • v)) ∧
    W.coact.comp e.toLinearMap =
      (TensorProduct.map e.toLinearMap
        ((LinearMap.mul ℂ B).flip Q.determinantCharacter)).comp Z.coact

/-- The actual middle-degree normalized cohomological induction. -/
def IsCohomologicallyInduced (Z : Representations.{u} Q.leviPair)
    (Y : Representations.{u} P) : Prop :=
  ∃ (W : Representations.{u} Q.parabolicPair) (M : Representations.{u} Q.ambientPair),
    Q.IsNormalizedInflation Z W ∧ Representations.IsCoinduced Q.parabolic.incl W M ∧
      Representations.IsDerivedZuckerman Q.restriction.toCoalgHom.toLinearMap d.inductionDegree M Y

/-- The designated representation is a subquotient of the prescribed
induction. Its lowest compact type is imposed separately, as in
Wong, Definition 4.7. No signature conclusion occurs in this definition. -/
def Selects (X : Representations.{u} P) : Prop :=
  ∃ (Z : Representations.{u} Q.leviPair) (Y N : Representations.{u} P)
    (i : N.V →ₗ[ℂ] Y.V) (q : N.V →ₗ[ℂ] X.V),
    Q.IsPrincipalSeries Z ∧ Q.IsCohomologicallyInduced Z Y ∧
      N.Intertwines Y i ∧ N.Intertwines X q ∧
      Function.Injective i ∧ Function.Surjective q

end BlockInductionCoordinates

/-- Attachment to the induced constituent, retaining the parameter on
each block before cohomological induction. Existence of such coordinates
is part of the standard interpretation, rather than an asserted axiom. -/
def HasInducedBlockData (d : UnitaryBlockDatum p q) : Prop :=
  ∃ (B D : Type u) (hB : CommRing B) (hD : CommRing D)
    (hBH : @HopfAlgebra ℂ B _ hB.toSemiring) (hDH : @HopfAlgebra ℂ D _ hD.toSemiring),
    letI := hB
    letI := hD
    letI := hBH
    letI := hDH
    ∃ Q : C.BlockInductionCoordinates d B D, Q.Selects (F.representation d)

end UnitaryMatrixCoordinates
end ClassicalFPP
