import Upq.PropagateRegularity
import Upq.DominanceBox

/-! # A family of weight vectors stable under the polynomial and compact maps -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L M : Space n}

/-- The vanishing conditions needed to pass to the simple quotient.
Linearity of the family is unnecessary. -/
structure StableFamily (A : Order n) where
  vanishes : ∀ L : Space n, L.V → Prop
  natural : ∀ {L M : Space n}, L.Rational → M.Rational →
    ∀ f : L.V →ₗ[ℂ] M.V, (∀ i j v, M.E i j (f v) = f (L.E i j v)) →
    ∀ x ∈ L.weight A.γ, vanishes L x → vanishes M (f x)
  lowest : ∀ {U : Space n}, U.Simple A.γ → ∀ x ∈ U.weight A.γ, vanishes U x → x = 0
  auxiliary : ∀ {L : Space n}, L.Rational → ∀ x ∈ L.defining.weight A.γ,
    vanishes L.defining x → vanishes L.defining (A.P L 0 x)

namespace Realization
variable {F : A.Realization} {S : L.V →ₗ[ℂ] F.Y.Y.V} {x : L.V}

theorem Represents.restrict_map (hs : F.Represents L S x) (hl : L.Rational)
    (hm : M.Rational) (f : M.V →ₗ[ℂ] L.V)
    (hf : ∀ i j v, L.E i j (f v) = f (M.E i j v)) :
    F.Represents M (S.comp f) (adjoint f x) ∧
    ∀ i j v, M.E i j (adjoint f v) = adjoint f (L.E i j v) := by
  obtain ⟨R,hr,rfl⟩ := hs
  exact ⟨⟨_,hr.precomp hl hm f hf,rfl⟩,hm.adjoint_equiv hl hf⟩

end Realization
end Upq.Angular.Order
