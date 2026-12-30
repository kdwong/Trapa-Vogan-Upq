import Upq.FrontOrder
import Upq.OmitOpposition

/-! # Restriction to the old indices and projection onto the two blocks -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}

namespace Order.FrontSplit
variable (S : FrontSplit C B g)

theorem wt {x : M.V} (hx : x ∈ M.weight C.γ) :
    x ∈ (M.subrank S.old).weight B.γ := by
  intro i
  rw [← S.old_γ]
  exact hx (S.old i)

theorem wt_defining {x : M.Bundle} (hx : x ∈ M.defining.weight C.γ) :
    (∀ i, M.component (S.head i) x ∈ (M.subrank S.old).weight B.γ) ∧
      M.restrictBundle S.old x ∈ (M.subrank S.old).defining.weight B.γ := by
  have he := (M.defining_weight _ _).mp hx
  constructor
  · intro i j
    simpa only [Pi.sub_apply,S.old_γ,box,(S.ne i j).symm,S.ne,if_false,sub_zero]
      using he (S.head i) (S.old j)
  · apply ((M.subrank S.old).defining_weight _ _).mpr
    intro i l
    rw [M.restrictBundle_apply]
    simpa only [Pi.sub_apply,S.old_γ,box,S.inj_old.eq_iff]
      using he (S.old i) (S.old l)

end Order.FrontSplit
end Upq.Angular
