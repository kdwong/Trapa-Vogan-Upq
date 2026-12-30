import Upq.CofactorTriangle
import Upq.SignedMap
import Upq.ScalarOrder

/-! # The quadratic polynomial with its inverse multiplied by all endpoint factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L u v) (t : ℝ)

def cofactor : Module.End ℂ L.Bundle :=
  A.reverse.eliminateList L v t A.reverse.labels * A.eliminateList L u t A.labels

def delta : ℝ := ∏ i, ((t - A.upperEnd i) * (t - A.lowerEnd i))

def adjugate := A.cofactor L A.upperEnd A.lowerEnd t

theorem cofactor_oriented (x : L.Bundle) :
    A.cofactor L u v t (A.oriented L u v t x) =
      (∏ i, (((t:ℂ) - u i) * ((t:ℂ) - v i))) • x := by
  rw [cofactor,oriented,Module.End.mul_apply,Module.End.mul_apply,eliminate_down,
    ← reverse_down,map_smul,eliminate_down,smul_smul,Finset.prod_mul_distrib]

theorem adjugate_P (x : L.Bundle) :
    A.adjugate L t (A.P L t x) = (A.delta t:ℂ) • x := by
  rw [adjugate,← oriented_P,cofactor_oriented,delta]
  push_cast
  rfl

theorem delta_continuous : Continuous A.delta := by
  unfold delta
  fun_prop

theorem eliminate_append (l w : List (Fin n)) :
    A.eliminateList L u t (l++w) = A.eliminateList L u t w * A.eliminateList L u t l := by
  induction l with
  | nil => simp [eliminateList]
  | cons i l ih => rw [List.cons_append,eliminateList,ih,eliminateList,mul_assoc]

theorem cofactor_support (h : ∃ l, A.labels = j :: l) (hk : k ≠ j) (x : L.Bundle) :
    L.component k (A.cofactor L u v (v j) x) = 0 := by
  obtain ⟨l,hl⟩ := h
  rw [cofactor,labels_reverse,hl,List.reverse_cons,eliminate_append,eliminateList,
    eliminateList,one_mul,Module.End.mul_apply,Module.End.mul_apply,eliminate_other _ _ _ _ hk]
  simp

end Order
end Upq.Angular
