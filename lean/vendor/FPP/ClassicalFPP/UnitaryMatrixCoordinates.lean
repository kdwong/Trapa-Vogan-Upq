import ClassicalFPP.ExternalUnitarySignatures
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section

open WithConv TauCeti.GeneralLinear
open scoped TensorProduct BigOperators

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complexified coordinate algebra of U(p) × U(q). -/
abbrev UnitaryCompactCoordinateAlgebra (p q : ℕ) :=
  coordinateHopfAlgebra ℂ p ⊗[ℂ] coordinateHopfAlgebra ℂ q

/-- The complex points of the complexification of U(p) × U(q). -/
abbrev UnitaryCompactMatrixGroup (p q : ℕ) :=
  Matrix.GeneralLinearGroup (Fin p) ℂ × Matrix.GeneralLinearGroup (Fin q) ℂ

/-- The standard realization of the complexified Lie algebra of U(p,q). -/
abbrev UnitaryMatrixLie (p q : ℕ) := Matrix (Fin (p + q)) (Fin (p + q)) ℂ

/-- The block diagonal matrix in the standard order of the p and q coordinates. -/
def unitaryBlockDiagonal {p q : ℕ}
    (a : Matrix (Fin p) (Fin p) ℂ) (b : Matrix (Fin q) (Fin q) ℂ) :
    UnitaryMatrixLie p q :=
  (Matrix.fromBlocks a 0 0 b).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The Hermitian matrix defining the real form U(p,q). -/
def unitarySignatureMatrix (p q : ℕ) : UnitaryMatrixLie p q :=
  unitaryBlockDiagonal (1 : Matrix (Fin p) (Fin p) ℂ) (-1 : Matrix (Fin q) (Fin q) ℂ)

/-- An algebraic identification of the compact complexification with
GL(p) × GL(q), including its coordinate functions and all complex points. -/
structure UnitaryCompactCoordinates (A₀ : Type*) [CommRing A₀] [HopfAlgebra ℝ A₀]
    (p q : ℕ) where
  coordinate : (ℂ ⊗[ℝ] A₀) ≃ₐ[ℂ] UnitaryCompactCoordinateAlgebra p q
  comul :
    (TensorProduct.map coordinate.toLinearMap coordinate.toLinearMap).comp
        (Coalgebra.comul (R := ℂ) (A := ℂ ⊗[ℝ] A₀)) =
      (Coalgebra.comul (R := ℂ) (A := UnitaryCompactCoordinateAlgebra p q)).comp
        coordinate.toLinearMap
  counit : (Coalgebra.counit (R := ℂ) (A := UnitaryCompactCoordinateAlgebra p q)).comp
      coordinate.toLinearMap = Coalgebra.counit
  points : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) ≃* UnitaryCompactMatrixGroup p q
  topEvaluation : ∀ k i j, ((points k).1 : Matrix (Fin p) (Fin p) ℂ) i j =
    k.ofConv (coordinate.symm (genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : coordinateHopfAlgebra ℂ q)))
  bottomEvaluation : ∀ k i j, ((points k).2 : Matrix (Fin q) (Fin q) ℂ) i j =
    k.ofConv (coordinate.symm ((1 : coordinateHopfAlgebra ℂ p) ⊗ₜ[ℂ] genericMatrix ℂ q i j))

namespace UnitaryCompactCoordinates

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
  (C : UnitaryCompactCoordinates A₀ p q)

def topEntry (i j : Fin p) : ℂ ⊗[ℝ] A₀ :=
  C.coordinate.symm (genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : coordinateHopfAlgebra ℂ q))

def bottomEntry (i j : Fin q) : ℂ ⊗[ℝ] A₀ :=
  C.coordinate.symm ((1 : coordinateHopfAlgebra ℂ p) ⊗ₜ[ℂ] genericMatrix ℂ q i j)

/-- Upper unipotence is stated directly on the matrix entries. -/
def IsUpperUnipotent {n : ℕ} (a : Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  (∀ i, (a : Matrix (Fin n) (Fin n) ℂ) i i = 1) ∧
    ∀ i j, j < i → (a : Matrix (Fin n) (Fin n) ℂ) i j = 0

/-- The highest weight is specified by its diagonal character and a
nonzero vector fixed by both standard upper unipotent subgroups. -/
def HasHighestWeight (τ : CompactType A₀) (μ : UnitaryWeight p q) : Prop :=
  ∃ (a : Fin p → ℤ) (b : Fin q → ℤ),
    (∀ i, μ.top i = (a i : ℝ)) ∧ (∀ j, μ.bottom j = (b j : ℝ)) ∧
      ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧
        (∀ k (t : Fin p → ℂˣ) (s : Fin q → ℂˣ),
          ((C.points k).1 : Matrix (Fin p) (Fin p) ℂ) = Matrix.diagonal (fun i ↦ (t i : ℂ)) →
          ((C.points k).2 : Matrix (Fin q) (Fin q) ℂ) = Matrix.diagonal (fun j ↦ (s j : ℂ)) →
          RationalComodule.atPoint k.ofConv τ.action v =
            (((∏ i, (t i : ℂ) ^ a i) * ∏ j, (s j : ℂ) ^ b j) • v)) ∧
        ∀ k, IsUpperUnipotent (C.points k).1 → IsUpperUnipotent (C.points k).2 →
          RationalComodule.atPoint k.ofConv τ.action v = v

end UnitaryCompactCoordinates

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]

/-- Matrix coordinates for the actual algebraic real pair of U(p,q).
The inclusion of the compact Lie algebra is fixed by differentiating the
coordinate entries, and the two conjugations define its prescribed real form. -/
structure UnitaryMatrixCoordinates {p q : ℕ}
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] (F : UnitarySignatureContext P p q) where
  compact : UnitaryCompactCoordinates A₀ p q
  lie : g ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q
  inclusion : ∀ D, lie (P.inclusion D) = unitaryBlockDiagonal
    (fun i j ↦ tangentFunctional (ℂ ⊗[ℝ] A₀) D (compact.topEntry i j))
    (fun i j ↦ tangentFunctional (ℂ ⊗[ℝ] A₀) D (compact.bottomEntry i j))
  adjoint : ∀ k Y, lie (RationalComodule.atPoint k.ofConv P.adjoint Y) =
    unitaryBlockDiagonal ((compact.points k).1 : Matrix (Fin p) (Fin p) ℂ)
        ((compact.points k).2 : Matrix (Fin q) (Fin q) ℂ) * lie Y *
      unitaryBlockDiagonal (((compact.points k).1)⁻¹ : Matrix (Fin p) (Fin p) ℂ)
        (((compact.points k).2)⁻¹ : Matrix (Fin q) (Fin q) ℂ)
  compactConjugation : ∀ k,
    (((compact.points (F.conjugation.coordinate.point k)).1 : Matrix (Fin p) (Fin p) ℂ) =
        (((compact.points k).1)⁻¹ : Matrix (Fin p) (Fin p) ℂ).conjTranspose) ∧
    (((compact.points (F.conjugation.coordinate.point k)).2 : Matrix (Fin q) (Fin q) ℂ) =
        (((compact.points k).2)⁻¹ : Matrix (Fin q) (Fin q) ℂ).conjTranspose)
  lieConjugation : ∀ Y, lie (F.conjugation.lie Y) =
    -(unitarySignatureMatrix p q * (lie Y).conjTranspose * unitarySignatureMatrix p q)

namespace UnitaryMatrixCoordinates

variable {p q : ℕ} {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

/-- A comodule isomorphism identifies two compact types independently of
their choices of coordinate vector spaces. -/
def CompactTypesEquivalent (τ σ : CompactType A₀) : Prop :=
  ∃ e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] (Fin σ.dim → ℂ),
    σ.action.coact.comp e.toLinearMap =
      (e.toLinearMap.rTensor (ℂ ⊗[ℝ] A₀)).comp τ.action.coact

/-- The compact labels are the usual highest weights and exhaust the
irreducible rational representations of U(p) × U(q). -/
def HasStandardCompactTypes : Prop :=
  (∀ μ hμ, C.compact.HasHighestWeight (F.compactType μ hμ) μ) ∧
    ∀ τ : CompactType A₀, ∃ (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral),
      CompactTypesEquivalent τ (F.compactType μ hμ)

/-- The prescribed tangent representations are the actual off-diagonal
matrix representations: A X B⁻¹ on p⁺ and B Y A⁻¹ on p⁻. -/
def HasStandardTangentRepresentations : Prop :=
  ∃ (plus : (Fin (p * q) → ℂ) ≃ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ)
    (minus : (Fin (p * q) → ℂ) ≃ₗ[ℂ] Matrix (Fin q) (Fin p) ℂ),
    (∀ k X, plus (RationalComodule.atPoint k.ofConv (F.tangent .plus) X) =
      ((C.compact.points k).1 : Matrix (Fin p) (Fin p) ℂ) * plus X *
        (((C.compact.points k).2)⁻¹ : Matrix (Fin q) (Fin q) ℂ)) ∧
    ∀ k Y, minus (RationalComodule.atPoint k.ofConv (F.tangent .minus) Y) =
      ((C.compact.points k).2 : Matrix (Fin q) (Fin q) ℂ) * minus Y *
        (((C.compact.points k).1)⁻¹ : Matrix (Fin p) (Fin p) ℂ)

end UnitaryMatrixCoordinates
end ClassicalFPP
