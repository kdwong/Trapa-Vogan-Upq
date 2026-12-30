import Upq.TailTriangles

/-! # The upper factor on a determinant character -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)
variable {M} {x : M.Bundle}

theorem determinant_eq (hm : M.Rational) (hx : x ∈ M.defining.weight C.γ)
    (h : C.blockHighest g M.defining x)
    (hc : ∀ i j, C.γ (S.head i) = C.γ (S.head j)) (i j : Fin g) (hij : i < j) :
    M.E (S.head j) (S.head i) (M.component (S.head j) x) = -M.component (S.head i) x := by
  have he := opposite_equal hm.defining hx (hc i j)
    (h _ _ (S.initial j) ((S.lt i j).mpr hij))
  have hh := congrArg (M.component (S.head j)) he
  rw [defining_apply,if_pos rfl,map_zero] at hh
  exact add_eq_zero_iff_eq_neg.mp hh

theorem head_up (hm : M.Rational) (hx : x ∈ M.defining.weight C.γ)
    (h : C.blockHighest g M.defining x)
    (hc : ∀ i j, C.γ (S.head i) = C.γ (S.head j))
    (hv : ∀ i, v (S.head i) = -a-1-i.val) (z : ℝ) :
    M.restrictBundle S.head (C.up M v z x) =
      ((z:ℂ)+a+g) • M.restrictBundle S.head x - S.R M (M.restrictBundle S.old x) := by
  apply (M.subrank S.head).bundle_ext
  intro i
  rw [restrictBundle_apply,up_apply,hv,S.sum,map_sub,map_smul,R_apply,contractAt_apply]
  simp only [S.lt,S.before,if_true]
  rw [← sum_filter]
  have he : ∑ j with i < j, M.E (S.head j) (S.head i) (M.component (S.head j) x) =
      ∑ _j ∈ Ioi i, -M.component (S.head i) x := by
    have he : univ.filter (i < ·) = Ioi i := by ext; simp
    rw [he]
    exact sum_congr rfl fun j hj ↦ S.determinant_eq hm hx h hc i j (mem_Ioi.mp hj)
  rw [he,sum_const,Fin.card_Ioi,← Nat.cast_smul_eq_nsmul ℂ,← sub_sub]
  congr 1
  rw [restrictBundle_apply,Nat.cast_sub (by omega : i.val ≤ g-1),
    Nat.cast_sub (by have := i.isLt; omega : 1 ≤ g)]
  push_cast
  module

end FrontSplit
end Upq.Angular.Order
