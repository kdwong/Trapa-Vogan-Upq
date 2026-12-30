import Upq.LayerTensor
import Upq.FrontOrientation

/-! # The sum of the two linear factors at complementary parameters -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

namespace Order

theorem linear_sum (A : Order n) {x : L.Bundle} (hx : x ∈ L.defining.weight (u+v))
    (a c : ℤ) (d : ℕ) :
    A.down L u (a+1+d) x + A.up L v c x = L.K (a+c) x + (d : ℂ) • x := by
  rw [Space.K_apply]
  apply L.bundle_ext
  intro i
  have he := (L.mem_weight _ _).mp ((L.defining_weight _ x).mp hx i) i
  simp only [Pi.add_apply,box,Pi.sub_apply,ite_true,Int.cast_sub,Int.cast_add,Int.cast_one,
    sub_smul,add_smul,one_smul] at he
  rw [map_add,down_apply,up_apply,map_add,map_sub,map_smul,map_smul,← A.two_parts L,he]
  push_cast
  module

variable (A) (a c) (F : L.LayerMap M b)

theorem down_into (u : Weight n) (z : ℝ) (x : L.Bundle) :
    (A.prepend (pair a c) 0).down M (frontWeight u a) z (F.into x) =
      F.into (A.down L u z x) := by
  apply M.bundle_ext
  intro i
  rw [down_apply,Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero => simp [fun i ↦ earlier_asymm (A.prepend_start (pair a c) i)]
  | succ i =>
    rw [front_old,F.into_old,F.into_old,down_apply,map_sub,map_smul,map_sum]
    simp only [F.into_zero,map_zero,ite_self,zero_add,F.into_old,F.old,A.prepend_earlier,
      apply_ite F.f]

theorem up_into (v : Weight n) (x : L.Bundle) :
    (A.prepend (pair a c) 0).up M (frontWeight v c) c (F.into x) =
      F.into (A.up L v c x) - M.insertAt 0 (F.lower x) := by
  apply M.bundle_ext
  intro i
  rw [up_apply,Fin.sum_univ_succ,map_sub,M.insert_apply]
  induction i using Fin.cases with
  | zero => simp [A.prepend_start,F.lower_apply]
  | succ i =>
    rw [front_old,F.into_old,F.into_old,up_apply,map_sub,map_smul,map_sum,if_neg
      (Fin.succ_ne_zero i).symm,sub_zero]
    simp only [F.into_zero,map_zero,ite_self,zero_add,F.into_old,F.old,A.prepend_earlier,
      apply_ite F.f]

end Order
end Upq.Angular
