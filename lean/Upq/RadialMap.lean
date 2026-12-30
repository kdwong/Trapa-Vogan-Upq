import Upq.PlanePolynomial
import Upq.DominanceBox
import Upq.HighestExchange

/-! # Intertwining by a succession of adjacent exchanges -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L M : Space n}

/-- A family of maps on compact multiplicities, normalized on the lowest type. -/
structure RadialMap (A B : Order n) where
  f : ∀ L : Space n, Module.End ℂ L.V
  weight : ∀ {L : Space n}, L.Rational → ∀ x ∈ L.weight A.γ, f L x ∈ L.weight B.γ
  natural : ∀ {L M : Space n}, L.Rational → M.Rational →
    ∀ g : L.V →ₗ[ℂ] M.V, (∀ i j v, M.E i j (g v) = g (L.E i j v)) →
    ∀ x, f M (g x) = g (f L x)
  lowest : ∀ {U : Space n}, U.Simple A.γ → ∀ x ∈ U.weight A.γ, f U x = x
  polynomial : ∀ {L : Space n}, L.Rational → ∀ x ∈ L.defining.weight A.γ, ∀ z : ℝ,
    f L.defining (A.P L z x) = B.P L z (f L.defining x)

namespace RadialMap
variable {B C : Order n}

def refl (A : Order n) : RadialMap A A where
  f _ := 1
  weight _ _ h := h
  natural _ _ _ _ _ := rfl
  lowest _ _ _ := rfl
  polynomial _ _ _ _ := rfl

def trans (h : A.γ = B.γ) (X : RadialMap A B) (Y : RadialMap B C) :
    RadialMap A C where
  f L := Y.f L * X.f L
  weight hl _ hx := Y.weight hl _ (X.weight hl _ hx)
  natural hl hm g hg x := by
    rw [Module.End.mul_apply,Module.End.mul_apply,X.natural hl hm g hg,Y.natural hl hm g hg]
  lowest hu x hx := by
    rw [Module.End.mul_apply,X.lowest hu x hx,Y.lowest (h ▸ hu) x (h ▸ hx)]
  polynomial hl x hx z := by
    rw [Module.End.mul_apply,Module.End.mul_apply,X.polynomial hl x hx,
      Y.polynomial hl _ (X.weight hl.defining x hx)]

def adjacent (A : Order n) (i j : Fin n) (hi : i.val+1 = j.val)
    (ht : A.ν (A.σ j) ≤ A.ν (A.σ i)) :
    RadialMap A (A.reorder (A.σ * Equiv.swap i j)) where
  f L := L.exchange A.γ (A.σ i) (A.σ j) (A.ν (A.σ i) - A.ν (A.σ j))
  weight hl _ hx := hl.exchange_stable _ _ _ hx
  natural hl hm g hg x := by
    unfold Space.exchange
    apply Hermitian.spectral_map
    intro v
    unfold Space.raise
    split <;> simp only [hl.adjoint,hm.adjoint,Module.End.mul_apply,hg]
  lowest hu _ hx := Space.highest_fixed hu.rational hu.dominant hx (hu.kill_highest hx)
    (A.σ.injective.ne (by omega)) _
  polynomial hl _ hx z := A.polynomial_swap A.σ i j hi ht hl hx z

end RadialMap
end Upq.Angular.Order
