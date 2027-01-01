import Upq.Aq.ThetaData
import AlgebraicFPP.Symplectic.UnitaryInducingOrientations
import SharedGK.Subquotients.Subobjects

/-! # Normalized induction from a quasisplit Levi -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.Vogan
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q}

/-- Dominant and antidominant split differential on the same Borel. -/
inductive Chamber
  | positive
  | negative

def Chamber.apply : Chamber → ℝ → ℝ
  | .positive, x => x
  | .negative, x => -x

namespace Data
variable (D : Data p q)

/-- Only the sizes and the placements of the factors are used in
the matrix description of a θ-stable parabolic. -/
abbrev layout : UnitaryBlockDatum p q where
  length := D.length
  block k := ⟨D.r k,D.s k,0,.rectangle,0⟩
  topBlock := D.top
  bottomBlock := D.bottom

abbrev degree := D.layout.inductionDegree

/-- The restriction of the fine determinant character to the compact
part of the split Cartan. Each paired circle acts on two lines. -/
def compact (v : D.Index) : ℤ :=
  if v.2.val < min (D.r v.1) (D.s v.1) then D.angular v.1
  else if D.r v.1 ≠ D.s v.1 ∧ v.2.val = min (D.r v.1) (D.s v.1) then
    if D.s v.1 < D.r v.1 then D.a v.1 else D.b v.1
  else 0

/-- The split differential plus the half-modulus of the minimal
parabolic in the Levi. -/
def differential (c : Chamber) (v : D.Index) : ℝ :=
  D.central v.1 + c.apply (D.radial v) + rho (D.r v.1 + D.s v.1) v.2

variable {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]

def line (c : Chamber) (Q : G.coords.BlockInductionCoordinates D.layout B H)
    (W : Representations.{0} Q.borelPair) : Prop :=
  Module.finrank ℂ W.V = 1 ∧
    (∀ X v, W.action X v =
      (∑ i, (D.differential c (Q.order i) : ℂ) *
        ((Q.splitBasis⁻¹ : UnitaryMatrixLie p q) * G.coords.lie (X : G.g) *
          (Q.splitBasis : UnitaryMatrixLie p q)) i i) • v) ∧
    ∀ (k : H →ₐ[ℂ] ℂ) v, RationalComodule.atPoint k W.coaction v =
      (∏ i, (k ((Q.cartanRestriction.comp Q.restriction)
        (G.coords.splitCompactMatrix Q.splitBasis i i))) ^ D.compact (Q.order i)) • v

/-- Right induction in degree n, with the nilradical determinant
twist. The first stage is normalized real principal induction in L. -/
def seriesAt (c : Chamber) (n : ℕ) (Q : G.coords.BlockInductionCoordinates D.layout B H)
    (Y : Representations.{0} G.pair) : Prop :=
  ∃ (W : Representations.{0} Q.borelPair) (M : Representations.{0} Q.splitLeviPair)
    (Z : Representations.{0} Q.leviPair) (e : Z.V →ₗ[ℂ] M.V)
    (U : Representations.{0} Q.parabolicPair) (N : Representations.{0} Q.ambientPair),
    D.line c Q W ∧
    Representations.IsCoinduced (LieSubalgebra.inclusion Q.borel_le) W M ∧
    Representations.IsZuckerman Q.cartanRestriction.toCoalgHom.toLinearMap M Z e ∧
    Q.IsNormalizedInflation Z U ∧ Representations.IsCoinduced Q.parabolic.incl U N ∧
    Representations.IsDerivedZuckerman Q.restriction.toCoalgHom.toLinearMap n N Y

def Series (G : UnitaryPair p q) (c : Chamber) (n : ℕ) (Y : Representations.{0} G.pair) : Prop :=
  ∃ (B H : Type) (_ : CommRing B) (_ : CommRing H)
    (_ : HopfAlgebra ℂ B) (_ : HopfAlgebra ℂ H)
    (Q : G.coords.BlockInductionCoordinates D.layout B H), D.seriesAt c n Q Y

end Data
end Upq.Aq.Vogan
end
