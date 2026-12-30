import AlgebraicFPP.SpectralReturnCoefficient

/-! The scalar exchange equation on the initial graded piece. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

variable [Algebra ℝ R]
  {E : Matrix I I R} {S T : Finset I} {t : R →ₗ[ℝ] ℝ}

/-- The cyclic vector is annihilated by each entry of negative grade.
Only the induced linear functional occurs here. -/
def Below (E : Matrix I I R) (S T : Finset I) (t : R →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : ℝ[X], ∀ i ∈ S, ∀ j ∈ T, ∀ r : R, t (r * aeval E p i j) = 0

theorem Below.commutator (h : Below E S T t) (p q : ℝ[X]) :
    pairing E S T t p q = t (∑ i ∈ S, ∑ j ∈ T, comm (aeval E p i j) (aeval E q j i)) := by
  simp only [pairing_apply,contraction,map_sum]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  rw [comm,map_sub,h p i hi j hj,sub_zero]

theorem Below.disjoint (h : Below E S T t) (ht : t 1 = 1) : Disjoint S T := by
  refine disjoint_left.mpr fun i hi hj ↦ ?_
  have he := h 1 i hi i hj 1
  rw [map_one,Matrix.one_apply,if_pos rfl,one_mul,ht] at he
  exact one_ne_zero he

theorem exchange (he : Covariant E E) (h : Below E S T t) (ht : t 1 = 1)
    {A B : Block}
    (hs : ∀ p r, t (r * principalTrace E S p) = t r * A.src p)
    (hd : ∀ p, t (principalTrace E T p) = B.dst p) :
    Block.Exchange A B (pairing E S T t) := by
  constructor
  · intro c q
    rw [pairing_apply,contraction]
    have hn := h.disjoint ht
    suffices (∑ i ∈ S, ∑ j ∈ T, aeval E (C c) i j * aeval E q j i) = 0 by
      rw [this,map_zero]
    refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := fun e ↦ disjoint_left.mp hn hi (e.symm ▸ hj)
    rw [aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.one_apply,
      if_neg hij,smul_zero,zero_mul]
  intro p q
  rw [h.commutator,h.commutator,← map_sub]
  have e : (∑ i ∈ S, ∑ j ∈ T, comm (aeval E (X*p) i j) (aeval E q j i)) -
      (∑ i ∈ S, ∑ j ∈ T, comm (aeval E p i j) (aeval E (X*q) j i)) =
      principalTrace E T p * principalTrace E S q -
        principalTrace E T q * principalTrace E S p := by
    rw [← principalTrace_product,← principalTrace_product,← sum_sub_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ exchange_entries he p q i j
  rw [e,map_sub,hs,hs,hd,hd]

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
