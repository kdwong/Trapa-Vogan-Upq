import Upq.AdjoinAt
import Upq.DefiningRational

/-! # Restricting the compact action away from one coordinate -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Space
variable (M) (j)

abbrev omitAt : Space n := M.subrank j.succAbove

def remainder : M.Bundle →ₗ[ℂ] (M.omitAt j).Bundle := M.restrictBundle j.succAbove

theorem remainder_apply (v : M.Bundle) (i : Fin n) :
    (M.omitAt j).component i (M.remainder j v) = M.component (j.succAbove i) v := rfl

theorem separate {u v : M.Bundle} (h : M.component j u = M.component j v)
    (he : M.remainder j u = M.remainder j v) : u = v := by
  apply M.bundle_ext
  intro i
  rcases j.eq_self_or_eq_succAbove i with e|⟨i,e⟩
  · rwa [e]
  · rw [e,← M.remainder_apply,← M.remainder_apply,he]

variable {M} {j}

theorem Rational.omitAt (hm : M.Rational) (j : Fin (n+1)) : (M.omitAt j).Rational :=
  hm.subrank Fin.succAbove_right_injective

theorem omit_weight {v : M.V} (hv : v ∈ M.weight (A.adjoinAt x j k).γ) :
    v ∈ (M.omitAt j).weight A.γ := by
  intro i
  simpa only [Order.γ,Order.adjoin_old] using hv (j.succAbove i)

theorem omit_defining {v : M.Bundle} (hv : v ∈ M.defining.weight (A.adjoinAt x j k).γ) :
    M.component j v ∈ (M.omitAt j).weight A.γ ∧
      M.remainder j v ∈ (M.omitAt j).defining.weight A.γ := by
  have he := (M.defining_weight _ _).mp hv
  constructor
  · intro i
    simpa only [Pi.sub_apply,Order.γ,Order.adjoin_old,box,Fin.succAbove_ne,if_false,sub_zero]
      using he j (j.succAbove i)
  · apply ((M.omitAt j).defining_weight _ _).mpr
    intro i l
    rw [M.remainder_apply]
    simpa only [Pi.sub_apply,Order.γ,Order.adjoin_old,box,Fin.succAbove_right_injective.eq_iff]
      using he (j.succAbove i) (j.succAbove l)

end Space
end Upq.Angular
