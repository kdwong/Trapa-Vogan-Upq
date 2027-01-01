import Upq.CartanJacobi
import Upq.CartanRows
import Upq.CartanPath

/-! # The real tangent vector to a translated exponential curve -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

open NormedSpace
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev LieMatrix (p q : ℕ) := Matrix (Index p q) (Index p q) ℂ

def RealTangent (X : LieMatrix p q) : Prop :=
  ∀ i k, conj (X i k) = -(sign i * sign k) * X k i

def Tangent (γ : ℝ → RealGroup p q) (X : LieMatrix p q) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun z ↦ parts (γ z) i j) ((parts (γ t) * X) i j) t

variable (G : UnitaryPair p q) {Z : G.g}

abbrev directions (Z : G.g) : LieMatrix p q := (G.coords.lie Z).submatrix finSumFinEquiv finSumFinEquiv

theorem real_directions (h : G.context.conjugation.lie Z = Z) :
    RealTangent (directions G Z) := by
  have he := G.coords.lieConjugation Z
  rw [h] at he
  rw [UnitaryMatrixCoordinates.BlockInductionCoordinates.signature_diagonal] at he
  intro i j
  have hj := congrFun (congrFun he (finSumFinEquiv j)) (finSumFinEquiv i)
  rw [Matrix.neg_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply] at hj
  unfold directions
  rw [Matrix.submatrix_apply,Matrix.submatrix_apply,hj]
  cases i <;> cases j <;> simp [sign,UnitarySection.row]

theorem tangent_curve (h : G.context.conjugation.lie Z = Z) (g : RealGroup p q) (t : ℝ) :
    Tangent (fun z ↦ g * path G h z) (directions G Z) t := by
  have hd := (hasDerivAt_exp_smul_const (G.coords.lie Z) t).const_mul (matrix g)
  intro i j
  let f : UnitaryMatrixLie p q →L[ℝ] ℂ :=
    (show UnitaryMatrixLie p q →ₗ[ℝ] ℂ from
      { toFun := fun M ↦ M (finSumFinEquiv i) (finSumFinEquiv j)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }).toContinuousLinearMap
  rw [directions,parts,submatrix_mul_equiv]
  have he := f.hasFDerivAt.comp_hasDerivAt t hd
  rw [← Matrix.mul_assoc] at he
  exact he

end Upq.Cartan
end
