import Upq.CasimirIncrement
import Upq.CasimirCoefficient
import Upq.TypeSplitting
import Mathlib.Tactic.Module

/-! # The tensor Casimir on an individual Pieri summand -/

noncomputable section
open Finset LinearMap
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space n)

theorem tensor_term (i j k : Fin n) (v : L.Bundle) :
    L.component k (L.defining.E i j (L.defining.E j i v)) =
    L.E i j (L.E j i (L.component k v)) +
    (if j = k then L.E i j (L.component i v) else 0) +
    (if i = k then L.E j i (L.component j v) else 0) +
    (if i = k then L.component i v else 0) := by
  rw [defining_apply,defining_apply,defining_apply,if_pos rfl,map_add]
  split_ifs <;> simp [add_assoc]

theorem tensor_quadratic (v : L.Bundle) (k : Fin n) :
    L.component k (L.defining.quadratic v) =
    L.quadratic (L.component k v) + (2 : ℂ) • L.component k (Order.omegaF L v) +
      (n : ℂ) • L.component k v := by
  rw [L.defining.quadratic_apply,map_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [map_sum]
    arg 2
    ext j
    rw [L.tensor_term]
  simp only [quadratic_apply,sum_add_distrib,sum_ite_eq',
    mem_univ,if_true,sum_ite_irrel,sum_const,card_univ,Fintype.card_fin,smul_zero,
    Order.casimir_apply,Nat.cast_smul_eq_nsmul]
  module

variable {L} {M : Space n} {δ : Weight n}

theorem Embedding.quadratic (e : M.Embedding L) (v : M.V) :
    L.quadratic (e.f v) = e.f (M.quadratic v) := by
  simp only [quadratic_apply,map_sum,e.equiv]

theorem Embedding.tensor_eigenvalue (e : M.Embedding L.defining) (hl : L.Simple δ)
    {k : Fin n} (hm : M.Simple (δ+box k)) (v : M.V) :
    Order.omegaF L (e.f v) = ((δ k : ℂ) - k.val) • e.f v := by
  apply L.bundle_ext
  intro i
  have he := L.tensor_quadratic (e.f v) i
  rw [e.quadratic,hm.quadratic,map_smul,map_smul,hl.quadratic,
    sub_eq_iff_eq_add.mp (casimir_increment δ k)] at he
  rw [map_smul]
  apply smul_right_injective _ (show (2 : ℂ) ≠ 0 by norm_num)
  have hh := eq_sub_of_add_eq' (eq_sub_of_add_eq he.symm)
  dsimp only
  rw [hh]
  module

end Upq.Angular.Space
