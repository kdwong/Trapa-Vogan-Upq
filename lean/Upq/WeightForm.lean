import Upq.OppositionAdjoint
import Upq.GramQuotient

/-! # The compact form as an operator on the weight space -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}

namespace Order
variable (A) (hl : L.Rational)

include hl in
theorem H_weight {x : L.V} (hx : x ∈ L.weight A.γ) : A.H L x ∈ L.weight A.γ := by
  unfold Order.H
  generalize A.word = w
  induction w generalizing x with
  | nil => exact hx
  | cons c w ih =>
    rw [operator,Module.End.mul_apply]
    exact ih (hl.exchange_stable _ _ _ hx)

def restricted (hl : L.Rational) : Module.End ℂ (L.weight A.γ) :=
  (A.H L).restrict (fun _ hx ↦ A.H_weight hl hx)

variable {A} {hl}

theorem restricted_symm (ha : A.Presents D) (hl : L.Rational) :
    (A.restricted hl).IsSymmetric :=
  fun x y ↦ hermitian ha hl x.property y.property

theorem Nonnegative.psd (h : A.Nonnegative L) (ha : A.Presents D) (hl : L.Rational) :
    (A.restricted hl).IsPositive :=
  ⟨restricted_symm ha hl,fun v ↦ h _ v.property⟩

theorem Nonnegative.null (h : A.Nonnegative L) (ha : A.Presents D) (hl : L.Rational)
    {x : L.V} (hx : x ∈ L.weight A.γ) (h₀ : (⟪A.H L x,x⟫_ℂ).re = 0) :
    A.H L x = 0 :=
  congrArg Subtype.val (Hermitian.null (h.psd ha hl) (x := ⟨x,hx⟩) h₀)

end Order
end Upq.Angular
