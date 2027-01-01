import Upq.Aq.BlockInflation
import Upq.Aq.BlockBounds

/-! # The split chamber has no effect on the central character of the Levi -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Upq.Aq.BlockInduction
open scoped Classical TensorProduct
namespace Upq.Aq.Vogan.Data
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {D : Data p q} {c : Chamber}
  (Q : G.coords.BlockInductionCoordinates D.layout B H)

def Principal (D : Data p q) (c : Chamber)
    (Q : G.coords.BlockInductionCoordinates D.layout B H)
    (Z : Representations.{0} Q.leviPair) : Prop :=
  ∃ (W : Representations.{0} Q.borelPair) (M : Representations.{0} Q.splitLeviPair)
    (e : Z.V →ₗ[ℂ] M.V), D.line c Q W ∧
      Representations.IsCoinduced (LieSubalgebra.inclusion Q.borel_le) W M ∧
      Representations.IsZuckerman Q.cartanRestriction.toCoalgHom.toLinearMap M Z e

theorem differential_sum (D : Data p q) (c : Chamber) (k : Fin D.length) :
    (∑ i : Fin (D.r k + D.s k), D.differential c ⟨k,i⟩) =
      ∑ i : Fin (D.r k + D.s k), D.differential .positive ⟨k,i⟩ := by
  have he : ∑ i : Fin (D.r k + D.s k), D.radial ⟨k,i⟩ = 0 := by
    let f (i : Fin (D.r k + D.s k)) := D.radial ⟨k,i⟩
    have hs (i) : f (Fin.revPerm i) = -f i := exponent_rev (d := D.datum) k i
    have e := Equiv.sum_comp Fin.revPerm f
    simp only [hs,sum_neg_distrib] at e
    change ∑ i, f i = 0
    linarith
  cases c <;> simp only [differential,Chamber.apply,sum_add_distrib,sum_neg_distrib,he,neg_zero]

theorem Principal.scalar {Z : Representations.{0} Q.leviPair}
    (hZ : D.Principal c Q Z) (z : Fin D.length → ℂ) :
    Scalar (d := D.datum) (D.place false true Q) z Z := by
  let R := D.place false true Q
  let Y := borel (d := D.datum) R z
  have hy : G.coords.lie Y.val = Matrix.diagonal (z ∘ D.datum.coordinateBlock) :=
    Rows.diag_matrix G _
  obtain ⟨W,M,e,hw,hm,he⟩ := hZ
  apply principal_scalar_of (d := D.datum) R z hm he Y hy
  intro v
  refine (hw.2.1 Y v).trans ?_
  apply congrArg (· • v)
  unfold UnitaryMatrixCoordinates.BlockInductionCoordinates.inducingDifferential
  let T := (((R.splitBasis⁻¹ : UnitaryMatrixLie p q) * G.coords.lie Y.val) *
    (R.splitBasis : UnitaryMatrixLie p q))
  have hi (i) : T i i = z (Q.order i).1 := by
    unfold T
    rw [hy,split_diagonal (d := D.datum) R z,Matrix.diagonal_apply_eq]
    rfl
  let f (b : Chamber) (v : D.Index) := (D.differential b v : ℂ) * z v.1
  change (∑ i, (D.differential c (Q.order i) : ℂ) * T i i) =
    ∑ i, ((D.datum.leviContent (Q.order i).1 + D.datum.splitExponent (Q.order i) +
      D.datum.splitRho (Q.order i) : ℝ) : ℂ) * T i i
  simp only [hi,← D.positive]
  change (∑ i, f c (Q.order i)) = ∑ i, f .positive (Q.order i)
  rw [Equiv.sum_comp Q.order (f c),Equiv.sum_comp Q.order (f .positive),
    Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [f,← sum_mul,← Complex.ofReal_sum,D.differential_sum c]

end Upq.Aq.Vogan.Data
end
