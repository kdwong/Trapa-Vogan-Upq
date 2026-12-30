import ClassicalFPP.UnitaryBlockData
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Statements of Theorems 3.1 and 3.2, relative to the supplied compact
highest-weight correspondence and the supplied Langlands realization of block
data. These correspondences are explicit arguments, not new axioms.
Identifying them with the actual U(p,q) correspondences is a separate obligation.
No theorem in this file asserts either of the two external propositions. -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]

/-- The representation-theoretic interpretation of the unitary block notation.
`compactType` is the usual highest-weight correspondence for U(p) × U(q),
`representation` is the selected irreducible Langlands constituent attached
to the oriented block datum (Wong, Definition 4.7), and the two tangent
representations are p⁺ and p⁻. No signature assertion is a field of this structure. -/
structure UnitarySignatureContext (P : GKCoordinates (ℂ ⊗[ℝ] A₀) g) [P.Presentation] (p q : ℕ) where
  conjugation : PairConjugation P
  compactType : (μ : UnitaryWeight p q) → μ.IsDominantIntegral → CompactType A₀
  representation : UnitaryBlockDatum p q → Representations.{u} P
  harishChandra : ∀ d, d.IsValid → (representation d).IsHarishChandra
  irreducible : ∀ d, d.IsValid → (representation d).IsIrreducible
  tangent : UnitaryDirection → RationalRepresentation A₀ (Fin (p * q) → ℂ)

namespace UnitarySignatureContext

variable {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- Full compact isotypic space; an absent type contributes zero. -/
def weightSpace (d : UnitaryBlockDatum p q) (μ : UnitaryWeight p q)
    (hμ : μ.IsDominantIntegral) : Submodule ℂ (F.representation d).V :=
  (F.compactType μ hμ).isotypic (F.representation d).coaction

def IsLowest (d : UnitaryBlockDatum p q) (μ : UnitaryWeight p q) : Prop :=
  ∃ hμ : μ.IsDominantIntegral,
    (F.compactType μ hμ).Occurs (F.representation d).coaction ∧
      ∀ (ν : UnitaryWeight p q) (hν : ν.IsDominantIntegral),
        (F.compactType ν hν).Occurs (F.representation d).coaction → μ.cost ≤ ν.cost

def PositiveOn (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (μ : UnitaryWeight p q) : Prop :=
  ∃ hμ : μ.IsDominantIntegral,
    (F.compactType μ hμ).Occurs (F.representation d).coaction ∧
      ∀ v ∈ F.weightSpace d μ hμ, v ≠ 0 → 0 < (H.toForm v v).re

def NegativeOn (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (τ : UnitaryWeight p q) : Prop :=
  ∃ hτ : τ.IsDominantIntegral, ∃ v ∈ F.weightSpace d τ hτ, (H.toForm v v).re < 0

/-- Actual occurrence in the indicated directional tensor product. -/
def IsDirectionalNeighbor (μ τ : UnitaryWeight p q) (ε : UnitaryDirection) : Prop :=
  ∃ (hμ : μ.IsDominantIntegral) (hτ : τ.IsDominantIntegral),
    letI := (F.compactType μ hμ).action
    letI := F.tangent ε
    (F.compactType τ hτ).Occurs
      (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₀) (Fin (F.compactType μ hμ).dim → ℂ)
        (Fin (p * q) → ℂ))

/-- A witness includes its sign, dominance, and occurrence in μ ⊗ p^ε. -/
def DirectionalWitness (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) : Prop :=
  F.NegativeOn d H (d.lowestWeight.shift ε i j) ∧
    F.IsDirectionalNeighbor d.lowestWeight (d.lowestWeight.shift ε i j) ε

/-- The fundamental-gap witness relative to the prescribed lowest type.
The boundary arguments in Section 3 of the manuscript give this form of
Wong, Theorem 5.2. -/
def FundamentalGapStatement : Prop :=
  ∀ (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation) (ℓ h : ℝ),
    d.IsValid → d.IsFundamental → H.toForm.Nondegenerate →
    F.IsLowest d d.lowestWeight → F.PositiveOn d H d.lowestWeight → d.HasGap ℓ h →
      ∃ ε i j, F.DirectionalWitness d H ε i j

/-- For an isolated rectangular block centered in a gap, the two directions
are asserted separately, as in Wong, formulas (12)--(13). -/
def RectangularDirectionsStatement : Prop :=
  ∀ (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (H : (F.representation d).InvariantHermitianForm F.conjugation) (ℓ h : ℝ),
    d.IsValid → d.length = 1 → (d.block k).shape = .rectangle →
    H.toForm.Nondegenerate → F.IsLowest d d.lowestWeight →
    F.PositiveOn d H d.lowestWeight → d.AvoidsGap ℓ h →
    ℓ < (d.block k).content → (d.block k).content < h →
      (∃ i j, F.DirectionalWitness d H .plus i j) ∧
      (∃ i j, F.DirectionalWitness d H .minus i j)

/-- The semi-spherical witness and its row-interchanged version. The raised
coordinate is the first coordinate of the constant row; the lowered coordinate
is the last coordinate of a constant segment in the other row. -/
def SemisphericalDirectionStatement : Prop :=
  ∀ (d : UnitaryBlockDatum p q) (a b : Fin d.length) (ε : UnitaryDirection)
    (H : (F.representation d).InvariantHermitianForm F.conjugation) (ℓ h : ℝ),
    d.IsValid → d.IsFundamental → (a : ℕ) = 0 → (b : ℕ) + 1 = d.length →
    d.IsSemisphericalOn a b ε → H.toForm.Nondegenerate →
    F.IsLowest d d.lowestWeight → F.PositiveOn d H d.lowestWeight →
    d.AvoidsGap ℓ h → (∀ k, (d.block k).content ≤ ℓ) → d.Reaches a h →
      ∃ i j, F.DirectionalWitness d H ε i j ∧
        (match ε with
         | .plus => (i : ℕ) = 0 ∧
             ∀ j', j < j' → d.lowestWeight.bottom j' < d.lowestWeight.bottom j
         | .minus => (j : ℕ) = 0 ∧
             ∀ i', i < i' → d.lowestWeight.top i' < d.lowestWeight.top i)

/-- Reversal is an isomorphism of the selected modules, not merely equality
of their infinitesimal characters. Reference: Wong, Example 4.9. -/
def ParallelogramReversalStatement : Prop :=
  ∀ (d : UnitaryBlockDatum p q) (k : Fin d.length),
    d.IsValid → (d.block k).IsParallelogram →
      (Nonempty (F.representation d ≅ F.representation (d.reversed k)) ↔
        ∀ i, (d.block k).exponent i ≠ 0)

/-- The four parts of the external Theorem 3.1. -/
def Theorem31Statement : Prop :=
  F.FundamentalGapStatement ∧ F.RectangularDirectionsStatement ∧
    F.SemisphericalDirectionStatement ∧ F.ParallelogramReversalStatement

/-- The isolated parallelogram assertion of Theorem 3.2, including both
strict exponent alternatives. For μ=((a+1)^r | a^r), the indicated shift is
((a+1)^(r-1),a | a+1,a^(r-1)). -/
def ParallelogramInwardStatement : Prop :=
  ∀ (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (H : (F.representation d).InvariantHermitianForm F.conjugation),
    d.IsValid → d.length = 1 → (d.block k).shape = .parallelogramPlus →
    H.toForm.Nondegenerate → F.IsLowest d d.lowestWeight →
    F.PositiveOn d H d.lowestWeight → d.ParallelogramExponents k →
      ∃ (i : Fin p) (j : Fin q), (i : ℕ) + 1 = p ∧ (j : ℕ) = 0 ∧
        F.DirectionalWitness d H .minus i j

/-- The interior-center alternative. A witness lies on the chosen block or
an immediately neighboring block whose center is also in the gap. -/
def InteriorBoundaryStatement : Prop :=
  ∀ (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (H : (F.representation d).InvariantHermitianForm F.conjugation) (ℓ h : ℝ),
    d.IsValid → d.IsFundamental → H.toForm.Nondegenerate →
    F.IsLowest d d.lowestWeight → F.PositiveOn d H d.lowestWeight →
    d.AvoidsGap ℓ h → ℓ < (d.block k).content → (d.block k).content < h →
      ∃ (t : Fin d.length) (ε : UnitaryDirection) (i : Fin p) (j : Fin q),
        ((t : ℕ) ≤ (k : ℕ) + 1 ∧ (k : ℕ) ≤ (t : ℕ) + 1) ∧
        ℓ < (d.block t).content ∧ (d.block t).content < h ∧
        d.topBlock i = t ∧ d.bottomBlock j = t ∧
        d.lowestWeight.DirectionalStrict ε i j ∧ F.DirectionalWitness d H ε i j

/-- The exterior boundary alternative. The witnessing interval begins at a
block reaching the upper endpoint and extends toward larger contents. An
interval consisting of one block is allowed. Both row orientations are retained. -/
def ExteriorBoundaryStatement : Prop :=
  ∀ (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation) (ℓ h : ℝ),
    d.IsValid → d.IsFundamental → H.toForm.Nondegenerate →
    F.IsLowest d d.lowestWeight → F.PositiveOn d H d.lowestWeight →
    d.AvoidsGap ℓ h → (∀ k, (d.block k).content ≤ ℓ) →
    (∃ k, d.Reaches k h) →
      ∃ (a b : Fin d.length) (ε : UnitaryDirection) (i : Fin p) (j : Fin q),
        d.Reaches a h ∧ a ≤ b ∧
        d.IsSemisphericalOn a b ε ∧ d.IsChainDirection a b ε i j ∧
        d.lowestWeight.DirectionalStrict ε i j ∧ F.DirectionalWitness d H ε i j

/-- The directional form of the exterior case used at a compact boundary.
The lowered row is free at the initial reaching block `k`. The witnessing
interval starts at `a`, within the same constant raised row from `k` to `b`.
The lowered coordinate is in the reaching block `a`. -/
def PrescribedExteriorBoundaryStatement : Prop :=
  ∀ (d : UnitaryBlockDatum p q) (k : Fin d.length) (ε : UnitaryDirection)
    (H : (F.representation d).InvariantHermitianForm F.conjugation) (ℓ h : ℝ),
    d.IsValid → d.IsFundamental → H.toForm.Nondegenerate →
    F.IsLowest d d.lowestWeight → F.PositiveOn d H d.lowestWeight →
    d.AvoidsGap ℓ h → (∀ c, (d.block c).content ≤ ℓ) → d.Reaches k h →
    (match ε with
    | .plus => ∃ j, d.bottomBlock j = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.bottom j
    | .minus => ∃ i, d.topBlock i = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.top i) →
      ∃ (a b : Fin d.length) (i : Fin p) (j : Fin q),
        k ≤ a ∧ a ≤ b ∧ d.Reaches a h ∧ d.IsSemisphericalOn k b ε ∧
        d.IsChainDirection a b ε i j ∧ d.lowestWeight.DirectionalStrict ε i j ∧
        F.DirectionalWitness d H ε i j

/-- The three parts of the external Theorem 3.2, including the directional
form of the exterior case. -/
def Theorem32Statement : Prop :=
  F.ParallelogramInwardStatement ∧ F.InteriorBoundaryStatement ∧
    F.ExteriorBoundaryStatement ∧ F.PrescribedExteriorBoundaryStatement

end UnitarySignatureContext
end ClassicalFPP
