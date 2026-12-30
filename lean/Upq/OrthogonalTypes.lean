import Upq.OrthogonalOpposition
import Upq.CompactSigns

/-! # Testing the form on simple compact modules -/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {M : Space n}

/-- Weyl's complete reducibility theorem and the highest weight classification
for the compact unitary group. See Etingof, Lie Groups and Lie Algebras I
and II, §§25–27. The given inner product makes the orthogonal complement
of each invariant subspace invariant, since the differential of Eᵢⱼ has
adjoint Eⱼᵢ. -/
axiom Space.External.complete (hm : M.Rational) : Nonempty M.Decomposition

theorem Order.nonnegative_of_simple (hm : M.Rational)
    (h : ∀ (L : Space n) δ, L.Simple δ → A.Nonnegative L) : A.Nonnegative M := by
  obtain ⟨U⟩ := Space.External.complete hm
  intro v hv
  obtain ⟨w,hw,rfl⟩ := U.expand hv
  rw [U.opposition_pair hm,Complex.re_sum]
  exact sum_nonneg fun i _ ↦ h _ _ (U.simple i) _ (hw i)

end Upq.Angular
