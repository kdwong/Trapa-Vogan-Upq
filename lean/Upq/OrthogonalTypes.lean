import Upq.OrthogonalOpposition
import Upq.CompactSigns

/-! # Testing the form on simple compact modules -/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {M : Space n}

theorem Order.nonnegative_of_simple (hm : M.Rational)
    (h : ∀ (L : Space n) δ, L.Simple δ → A.Nonnegative L) : A.Nonnegative M := by
  obtain ⟨U⟩ := Space.External.complete hm
  intro v hv
  obtain ⟨w,hw,rfl⟩ := U.expand hv
  rw [U.opposition_pair hm,Complex.re_sum]
  exact sum_nonneg fun i _ ↦ h _ _ (U.simple i) _ (hw i)

end Upq.Angular
