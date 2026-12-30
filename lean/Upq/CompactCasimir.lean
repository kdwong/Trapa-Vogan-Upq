import Upq.CompactModule

/-! # The quadratic Casimir of the compact factor -/

noncomputable section
open Finset LinearMap
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space n)

def quadratic : Module.End ℂ L.V := ∑ i, ∑ j, L.E i j * L.E j i

theorem quadratic_apply (v : L.V) :
    L.quadratic v = ∑ i, ∑ j, L.E i j (L.E j i v) := by
  simp only [quadratic,LinearMap.sum_apply,Module.End.mul_apply]

variable {L} (h : L.Rational)
include h

theorem Rational.commute_term (a b i j : Fin n) (v : L.V) :
    L.E a b (L.E i j (L.E j i v)) - L.E i j (L.E j i (L.E a b v)) =
      (if b = i then L.E a j (L.E j i v) else 0) -
      (if a = j then L.E i b (L.E j i v) else 0) +
      ((if b = j then L.E i j (L.E a i v) else 0) -
      (if a = i then L.E i j (L.E j b v) else 0)) := by
  rw [sub_eq_iff_eq_add.mp (h.bracket a b i j _),
    sub_eq_iff_eq_add.mp (h.bracket a b j i v),map_add,map_sub]
  split_ifs <;> (try simp only [map_zero]) <;> abel

theorem Rational.commute_quadratic (a b : Fin n) (v : L.V) :
    L.E a b (L.quadratic v) = L.quadratic (L.E a b v) := by
  apply sub_eq_zero.mp
  simp only [quadratic_apply,map_sum,← sum_sub_distrib]
  simp only [h.commute_term,sum_add_distrib,sum_sub_distrib,sum_ite_eq,sum_ite_irrel,
    mem_univ,if_true,sum_const_zero]
  abel

end Upq.Angular.Space
