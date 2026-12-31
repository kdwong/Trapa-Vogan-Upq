import Upq.Aq.WeylTrace

/-! # The weight multiplicities satisfy the quadratic character equation -/

noncomputable section
open Upq.Angular Finset Equiv
open scoped Classical
namespace Upq.CompactCharacter
variable {n : ℕ}

variable {V : Space n} {μ : Weight n} {S : Finset (Weight n)}

def series (S : Finset (Weight n)) (f : Weight n → ℂ) : Polynomial n :=
  ∑ a ∈ S, AddMonoidAlgebra.single a (f a)

def character (V : Space n) (S : Finset (Weight n)) := series S (degree V)

def rootTrace (h : V.Rational) (S : Finset (Weight n)) (i j : Fin n) :=
  series S (fun a ↦ coefficient h a i j)

theorem series_coeff {f : Weight n → ℂ} (hs : ∀ a, f a ≠ 0 → a ∈ S)
    (a : Weight n) : (series S f).coeff a = f a := by
  rw [series,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  by_cases ha : a ∈ S
  · simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ha]
  simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ha,not_not.mp (mt (hs a) ha)]

theorem trace_coeff (h : V.Rational) (hs : ∀ a, degree V a ≠ 0 → a ∈ S)
    (a : Weight n) (i j : Fin n) :
    (rootTrace h S i j).coeff a = coefficient h a i j := by
  apply series_coeff
  intro b hb
  apply hs
  intro hz
  unfold degree at hz
  have he : Module.finrank ℂ (V.weight b) = 0 := by exact_mod_cast hz
  have := Module.finrank_zero_iff.mp he
  exact hb (by rw [coefficient,Subsingleton.elim (back h b i j) 0,map_zero])

theorem diagonal_coeff (u : Weight n → ℂ) (P : Polynomial n) (a : Weight n) :
    (diagonal u P).coeff a = P.coeff a * u a := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hx,hy,add_mul]
  | single b y =>
    rw [diagonal_single]
    simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split <;> simp_all

theorem relations (h : V.Simple μ) (hs : ∀ a, degree V a ≠ 0 → a ∈ S) :
    TraceRelations (character V S) (rootTrace h.rational S) (casimirValue μ) := by
  constructor
  · intro i j
    ext a
    rw [exp,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,trace_coeff _ hs,trace_coeff _ hs,
      cyclic h.rational a]
    congr 1
    abel
  · intro i j
    ext a
    rw [AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,Finsupp.sub_apply,
      trace_coeff _ hs,trace_coeff _ hs,bracket,deriv,deriv,diagonal_coeff,diagonal_coeff,
      character,series_coeff hs,mul_sub]
  ext a
  simp only [two_mul,laplace,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,diagonal_coeff,
    character,series_coeff hs,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,trace_coeff _ hs]
  rw [← two_mul,trace_formula h]

end Upq.CompactCharacter
