import Upq.EquivariantSymbol
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Words in a generic matrix and the two row projections

The span of I and J contains both row projections (I ± J)/2.
The degree counts occurrences of the generic matrix alone. -/

noncomputable section
open Finset
namespace Upq.Kernel
variable {p q : ℕ} {n m : ℕ}

inductive Word : ℕ → (Mat p q → Mat p q) → Prop
  | one : Word 0 (fun _ ↦ 1)
  | row : Word 0 (fun _ ↦ J p q)
  | letter : Word 1 (fun X ↦ X)
  | mul {n m A B} : Word n A → Word m B → Word (n+m) (fun X ↦ A X * B X)

theorem homogeneous_sum {ι : Type} (s : Finset ι) {f : ι → Mat p q → ℂ}
    (h : ∀ i, Homogeneous n (f i)) : Homogeneous n (fun X ↦ ∑ i ∈ s, f i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Homogeneous.zero (p := p) (q := q) n
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

variable {A B : Mat p q → Mat p q}

theorem Word.entry (ha : Word n A) (i j : Index p q) :
    Homogeneous n (fun X ↦ A X i j) := by
  induction ha generalizing i j with
  | one | row => exact .constant _
  | letter => exact .entry _ _
  | @mul n m A B ha hb ia ib =>
    simp only [Matrix.mul_apply]
    exact homogeneous_sum _ (f := fun k X ↦ A X i k * B X k j)
      (fun k ↦ (ia i k).mul (ib k j))

theorem Word.homogeneous (ha : Word n A) :
    Homogeneous n (fun X ↦ Matrix.trace (A X)) :=
  homogeneous_sum univ (f := fun i X ↦ A X i i) (fun i ↦ ha.entry i i)

theorem direction_mul (a b : Index p q) (X Y : Mat p q) :
    direction a b (X * Y) = direction a b X * Y + X * direction a b Y := by
  simp only [direction, sub_mul, mul_sub, Matrix.mul_assoc]
  abel

theorem direction_J {a b : Index p q} (h : sign a = sign b) :
    direction a b (J p q) = 0 := by
  simpa only [direction,J,Ring.lie_def,h,sub_self,zero_smul] using
    Langlands.RealCoveringGroups.matrixDiagonal_lie_single sign a b (1 : ℂ)

theorem Word.derivative (ha : Word n A) {a b : Index p q} (hab : sign a = sign b)
    (X : Mat p q) (i j : Index p q) :
    HasDerivAt (fun t : ℂ ↦ A (X + t • direction a b X) i j)
      (direction a b (A X) i j) 0 := by
  induction ha generalizing i j with
  | one =>
    simp only [direction, one_mul, mul_one, sub_self, Matrix.zero_apply]
    exact hasDerivAt_const _ _
  | row =>
    rw [direction_J hab]
    exact hasDerivAt_const _ _
  | letter =>
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const
      (direction a b X i j)).const_add (X i j)
  | @mul n m A B ha hb ia ib =>
    rw [direction_mul, Matrix.add_apply]
    simp only [Matrix.mul_apply, ← sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro k _
    simpa only [zero_smul, add_zero] using (ia i k).fun_mul (ib k j)

theorem Word.fixed (ha : Word n A) : FixedPolynomial (fun X ↦ Matrix.trace (A X)) := by
  intro a b hab X
  have h : Matrix.trace (direction a b (A X)) = 0 := by
    rw [direction, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have ht : HasDerivAt (fun t : ℂ ↦ Matrix.trace (A (X + t • direction a b X)))
      (Matrix.trace (direction a b (A X))) 0 :=
    HasDerivAt.fun_sum (u := univ)
      (A := fun i t ↦ A (X + t • direction a b X) i i)
      (A' := fun i ↦ direction a b (A X) i i) (fun i _ ↦ ha.derivative hab X i i)
  rwa [h] at ht

end Upq.Kernel
