import Upq.CasimirHighest
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! # The shifted quadratic Casimir and its action on formal characters -/

noncomputable section
open Upq.Angular Finset Equiv
open scoped Classical
namespace Upq.CompactCharacter
variable {n : ℕ}

abbrev Polynomial (n : ℕ) := AddMonoidAlgebra ℂ (Weight n)

def exp (a : Weight n) : Polynomial n := AddMonoidAlgebra.single a 1

theorem exp_zero : exp (0 : Weight n) = 1 := rfl

theorem exp_add (a b : Weight n) : exp (a+b) = exp a * exp b := by
  simp [exp,AddMonoidAlgebra.single_mul_single]

def positions (n : ℕ) : Weight n := fun i ↦ i.val

def shift (σ : Perm (Fin n)) : Weight n := positions n - positions n ∘ σ

def score (a : Weight n) : ℤ :=
  (∑ i, a i ^ 2) + 2 * (∑ i, -(i.val : ℤ) * a i) + ((n : ℤ)-1) * ∑ i, a i

theorem linear_part (a : Weight n) :
    ∑ i, ∑ j, (if i < j then a i - a j else 0) =
      2 * (∑ i, -(i.val : ℤ) * a i) + ((n : ℤ)-1) * ∑ i, a i := by
  have hh (i j : Fin n) : (if i < j then a i - a j else 0) =
      (if i < j then a i else 0) - (if i < j then a j else 0) := by split <;> simp
  simp only [hh,sum_sub_distrib]
  rw [sum_comm (f := fun i j ↦ if i < j then a j else 0),← sum_sub_distrib,mul_sum,mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h₁ : (univ.filter (i < ·)) = Ioi i := by ext; simp
  have h₂ : (univ.filter (· < i)) = Iio i := by ext; simp
  rw [← sum_filter,← sum_filter,h₁,h₂,sum_const,sum_const,Fin.card_Ioi,Fin.card_Iio,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub (show i.val ≤ n-1 by omega),
    Nat.cast_sub (show 1 ≤ n from (Nat.zero_le _).trans_lt i.isLt)]
  push_cast
  ring

theorem casimir_eq (a : Weight n) : casimirValue a = (score a : ℂ) := by
  rw [score,add_assoc,← linear_part]
  simp [casimirValue,sq,apply_ite (Int.cast : ℤ → ℂ)]

theorem score_shift (a : Weight n) (σ : Perm (Fin n)) :
    score (a ∘ σ + shift σ) = score a := by
  have h (x : Weight n) : score x =
      ∑ i, (x i - (i.val : ℤ))^2 - ∑ i : Fin n, (i.val : ℤ)^2 + ((n:ℤ)-1) * ∑ i, x i := by
    rw [score,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h,h]
  have he (i : Fin n) :
      (a ∘ σ + shift σ) i - (i.val : ℤ) = a (σ i) - ((σ i).val : ℤ) := by
    simp only [Pi.add_apply,Function.comp_apply,shift,Pi.sub_apply,positions]
    abel
  simp_rw [he]
  rw [Equiv.sum_comp σ (fun i ↦ (a i - (i.val : ℤ))^2)]
  simp only [Pi.add_apply,shift,Pi.sub_apply,sum_add_distrib,sum_sub_distrib,
    Function.comp_apply,Equiv.sum_comp,sub_self,add_zero]

theorem casimir_shift (a : Weight n) (σ : Perm (Fin n)) :
    casimirValue (a ∘ σ + shift σ) = casimirValue a := by
  rw [casimir_eq,casimir_eq,score_shift]

/-- Multiplication of each coefficient by a function of its weight. -/
def diagonal (u : Weight n → ℂ) : Polynomial n →+ Polynomial n :=
  AddMonoidAlgebra.liftNC (AddMonoidAlgebra.singleAddHom 0)
    (fun a ↦ AddMonoidAlgebra.single a.toAdd (u a.toAdd))

theorem diagonal_single (u : Weight n → ℂ) (a : Weight n) (x : ℂ) :
    diagonal u (AddMonoidAlgebra.single a x) = AddMonoidAlgebra.single a (x * u a) := by
  simp [diagonal,AddMonoidAlgebra.liftNC_single,AddMonoidAlgebra.single_mul_single]

abbrev deriv (i : Fin n) := diagonal (fun a ↦ (a i : ℂ))
abbrev laplace (n : ℕ) := diagonal (n := n) casimirValue

theorem product (i : Fin n) (F H : Polynomial n) :
    deriv i (F * H) = deriv i F * H + F * deriv i H := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul,add_mul]; abel
  | single a x =>
    induction H using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add z w hz hw => rw [mul_add,map_add,hz,hw,map_add,mul_add,mul_add]; abel
    | single b y =>
      simp only [deriv,AddMonoidAlgebra.single_mul_single,diagonal_single,
        Pi.add_apply,Int.cast_add,← AddMonoidAlgebra.single_add]
      congr 1
      ring

theorem single_sum {ι : Type} (s : Finset ι) (a : Weight n) (f : ι → ℂ) :
    (∑ i ∈ s, AddMonoidAlgebra.single a (f i)) = AddMonoidAlgebra.single a (∑ i ∈ s, f i) :=
  (map_sum (AddMonoidAlgebra.singleAddHom a) f s).symm

theorem laplace_product (F H : Polynomial n) :
    laplace n (F * H) = laplace n F * H + F * laplace n H +
      2 * ∑ i, deriv i F * deriv i H := by
  have hv (a b : Weight n) : casimirValue (a+b) =
      casimirValue a + casimirValue b + 2 * ∑ i, (a i : ℂ) * b i := by
    simp only [casimir_eq,score,Pi.add_apply,Int.cast_add,sq,add_mul,mul_add,sum_add_distrib,
      Int.cast_sum,Int.cast_mul,mul_comm (b _) (a _)]
    ring
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [add_mul,map_add,hx,hy,sum_add_distrib,mul_add]
    ring
  | single a x =>
    induction H using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add z w hz hw =>
      simp only [mul_add,map_add,hz,hw,sum_add_distrib]
      ring
    | single b y =>
      simp only [deriv,laplace,AddMonoidAlgebra.single_mul_single,diagonal_single,hv,
        two_mul,← AddMonoidAlgebra.single_add,single_sum]
      congr 1
      simp only [mul_mul_mul_comm x _ y,← mul_sum]
      ring

end Upq.CompactCharacter
