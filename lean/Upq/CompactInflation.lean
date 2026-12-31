import Upq.LowerType
import Upq.CompactTheory

/-! # Inflation of a lower compact representation to the product -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular
variable {n p : ℕ} {L : Space n}

def Angular.Space.inflate (L : Space n) (p : ℕ) : Compact.Action p n L.V
  | .inr i, .inr j => L.E i j
  | _, _ => 0

namespace Angular.Space

theorem inflate_rational (h : L.Rational) (p : ℕ) : Compact.Rational (L.inflate p) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l hij hkl x
    rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;> rcases l with l|l
    all_goals try norm_num [sign] at hij
    all_goals try norm_num [sign] at hkl
    all_goals simp [inflate]
    exact h.bracket _ _ _ _ _
  · intro x
    refine ⟨⊤,Submodule.mem_top,fun _ _ _ _ _ ↦ Submodule.mem_top,?_⟩
    infer_instance
  · intro v
    refine Submodule.span_mono ?_ (h.integral v)
    rintro x ⟨γ,hx⟩
    refine ⟨Sum.elim 0 γ,?_⟩
    rintro (i|i)
    · simp [inflate]
    · exact hx i

end Angular.Space

end Upq
