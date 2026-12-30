import Upq.HeadScalar

/-! # The signed order of the dual list in (104) -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}

abbrev DetOrder (A : Order m) (B : Order n) (g : ℕ) (a b : ℤ) :=
  Arrangement A B (fun i : Fin g ↦ a-b+i.val) (fun i ↦ -a-1-i.val)

theorem dual_portion (a b : ℤ) (g : ℕ) :
    dual (portion (b+1) (a+1) g) =
    ∑ i : Fin g, ({pair (a-b+i.val) (-a-1-i.val)} : Rows) := by
  induction g generalizing a with
  | zero => simp [portion,dual]
  | succ g ih =>
    rw [portion,dual_cons,Fin.sum_univ_succ,ih (a+1),← Multiset.singleton_add]
    congr 1
    · apply congrArg (fun x : Row ↦ ({x} : Rows))
      ext <;> simp [slot,Row.dual,pair] <;> omega
    · apply sum_congr rfl
      intro i _
      simp only [Fin.val_succ,Nat.cast_succ]
      congr 2 <;> omega

theorem det_order {D : Rows} (ha : A.Presents (dual (portion (b+1) (a+1) g + D)))
    (hb : B.Presents (dual D)) : Nonempty (DetOrder A B g a b) := by
  apply arrange
  rw [ha.1,dual_add,dual_portion,hb.1]

namespace DetOrder
variable (Y : DetOrder A B g a b)

theorem character (i : Fin g) : A.γ (Y.S.head i) = -b-1 := by
  rw [← Y.endpoints.sum,Pi.add_apply,Y.first_u,Y.first_v]
  omega

theorem successive : (A.reorder Y.σ).successive g Y.u (a-b) := by
  intro i hi
  obtain ⟨j,rfl⟩ := Y.S.of_initial hi
  rw [Y.first_u,FrontSplit.head,Y.S.first]

theorem ordered : (A.reorder Y.σ).orderedBlock g := by
  intro i j hj hij
  obtain ⟨p,rfl⟩ := Y.S.of_initial (initial_of_earlier hj hij)
  obtain ⟨q,rfl⟩ := Y.S.of_initial hj
  exact le_of_eq ((Y.character q).trans (Y.character p).symm)

end DetOrder
end Upq.Angular.Order
