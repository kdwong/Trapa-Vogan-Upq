import Upq.Symbols

/-! # The symbol as an endomorphism of the matrix space -/

noncomputable section
open Finset
namespace Upq.Kernel
open TensorPair
variable {p q : ℕ}

abbrev Coefficients (p q : ℕ) := KernelSpace (Index p q) ℂ
abbrev Polynomial (p q : ℕ) := Mat p q → Coefficients p q

def act (L : Coefficients p q) (Z : Mat p q) : Mat p q :=
  Matrix.of (fun j i ↦ evaluate (Algebra.lmul ℂ ℂ) L (fun k l ↦ Z l k) i j)

theorem act_apply (L : Coefficients p q) (Z : Mat p q) (j i : Index p q) :
    act L Z j i = ∑ k, ∑ l, L i j l k * Z l k := rfl

theorem act_product (L M : Coefficients p q) (Z : Mat p q) :
    act (product L M) Z = act L (act M Z) := by
  ext j i
  simp only [act, Matrix.of_apply, evaluate_product, Module.End.mul_apply]

theorem act_add (L M : Coefficients p q) (Z : Mat p q) :
    act (L+M) Z = act L Z + act M Z := by
  ext j i
  simp only [act, Matrix.of_apply, evaluate_add, LinearMap.add_apply, Pi.add_apply,
    Matrix.add_apply]

theorem act_scalar (r : ℂ) (Z : Mat p q) : act (scalar r) Z = r • Z := by
  ext j i
  simp [act, scalar_evaluation]

theorem act_first (A Z : Mat p q) : act (first (fun i j ↦ A j i)) Z = Z * A := by
  ext j i
  simp only [act, Matrix.of_apply, first_evaluation, left_apply, lmul_apply,
    Matrix.mul_apply, mul_comm]

theorem act_second (A Z : Mat p q) : act (second (fun i j ↦ A j i)) Z = A * Z := by
  ext j i
  simp only [act, Matrix.of_apply, second_evaluation, right_apply, lmul_apply,
    Matrix.mul_apply]

theorem act_contraction (Z : Mat p q) :
    act (contraction (Index p q) ℂ) Z = Matrix.trace Z • (1 : Mat p q) := by
  ext j i
  simp [act, contraction_evaluation, Matrix.one_apply, Matrix.trace, eq_comm (a := i) (b := j)]

/-- Pair the output matrix with a second independent matrix. -/
def marked (L : Polynomial p q) (X Y Z : Mat p q) : ℂ :=
  Matrix.trace (Y * act (L X) Z)

theorem marked_single (L : Polynomial p q) (X : Mat p q) (i j l k : Index p q) :
    marked L X (Matrix.single i j 1) (Matrix.single l k 1) = L X i j l k := by
  simp [marked, Matrix.trace_single_mul, act_apply, Matrix.single_apply,
    ite_and, mul_ite]

theorem marked_injective : Function.Injective (marked (p := p) (q := q)) := by
  intro L M h
  funext X i j l k
  rw [← marked_single L X i j l k, ← marked_single M X i j l k, h]

def J (p q : ℕ) : Mat p q := Matrix.diagonal sign

theorem diag_J : (diagonal sign : Index p q → Index p q → ℂ) =
    fun i j ↦ J p q j i := by
  funext i j
  by_cases h : i = j <;> simp [diagonal, J, h, Ne.symm]

end Upq.Kernel
