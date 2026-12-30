import Upq.FinalOrientation
import Upq.ExchangeSymmetry
import Upq.RadialMap

/-! # Normalized maps from a presenting order to every signed order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {u v : Weight n} {σ : Perm (Fin n)} {D : Rows}

open Space

structure SignedMap (A : Order n) (σ : Perm (Fin n)) (u v : Weight n) where
  f : ∀ L : Space n, Module.End ℂ L.V
  weight : ∀ {L : Space n}, L.Rational → ∀ x ∈ L.weight A.γ, f L x ∈ L.weight A.γ
  natural : ∀ {L M : Space n}, L.Rational → M.Rational →
    ∀ g : L.V →ₗ[ℂ] M.V, (∀ i j v, M.E i j (g v) = g (L.E i j v)) →
    ∀ x, f M (g x) = g (f L x)
  fixes : ∀ {L : Space n}, L.Rational → ∀ x ∈ L.weight A.γ,
    (∀ i j, i < j → L.E i j x = 0) → f L x = x
  projection : ∀ {L : Space n}, L.Rational → ∀ x ∈ L.weight A.γ,
    (∀ i j, i < j → L.E i j x = 0) → ∀ y, ⟪x,f L y⟫_ℂ = ⟪x,y⟫_ℂ
  polynomial : ∀ {L : Space n}, L.Rational → ∀ x ∈ L.defining.weight A.γ, ∀ z : ℝ,
    f L.defining (A.P L z x) = (A.reorder σ).oriented L u v z (f L.defining x)

namespace SignedMap

def initial (A : Order n) : SignedMap A A.σ A.upperEnd A.lowerEnd where
  f _ := 1
  weight _ _ hx := hx
  natural _ _ _ _ _ := rfl
  fixes _ _ _ _ := rfl
  projection _ _ _ _ _ := rfl
  polynomial := by
    intro L hl x hx z
    exact LinearMap.congr_fun (A.oriented_P L z).symm x

def step (ha : Antitone A.γ) (huv : A.Endpoints u v) (X : SignedMap A σ u v)
    (i j : Fin n) (hi : i.val+1 = j.val)
    (ht : orientationRadius u v (σ j) ≤ orientationRadius u v (σ i)) :
    SignedMap A (σ * swap i j) u v where
  f L := L.exchange A.γ (σ i) (σ j)
    (orientationRadius u v (σ i) - orientationRadius u v (σ j)) * X.f L
  weight hl _ hx := hl.exchange_stable _ _ _ (X.weight hl _ hx)
  natural hl hm g hg x := by
    rw [Module.End.mul_apply,Module.End.mul_apply,X.natural hl hm g hg]
    unfold Space.exchange
    apply Hermitian.spectral_map
    intro w
    unfold Space.raise
    split <;> simp only [hl.adjoint,hm.adjoint,Module.End.mul_apply,hg]
  fixes hl x hx hk := by
    rw [Module.End.mul_apply,X.fixes hl x hx hk]
    exact highest_fixed hl ha hx hk (σ.injective.ne (by omega)) _
  projection hl x hx hk y := by
    rw [Module.End.mul_apply,highest_projection hl ha hx hk (σ.injective.ne (by omega)),
      X.projection hl x hx hk]
  polynomial hl x hx z := by
    rw [Module.End.mul_apply,X.polynomial hl x hx z,Module.End.mul_apply]
    exact A.oriented_swap huv.sum σ i j hi ht hl (X.weight hl.defining x hx) z

def finalStep {i : Fin n} (hi : FinalLabel σ i)
    (X : SignedMap A σ (Function.update u i (v i)) (Function.update v i (u i))) :
    SignedMap A σ u v where
  f := X.f
  weight := X.weight
  natural := X.natural
  fixes := X.fixes
  projection := X.projection
  polynomial hl x hx z := by
    rw [X.polynomial hl x hx z,oriented_last _ _ _ _ hi]

end SignedMap

theorem signed_map (ha : A.Presents D) (huv : A.Endpoints u v) (σ : Perm (Fin n)) :
    Nonempty (SignedMap A σ u v) :=
  signed_induction ha (fun τ a c ↦ Nonempty (SignedMap A τ a c)) ⟨.initial A⟩
    (fun _ _ _ h i j hi ht ⟨X⟩ ↦ ⟨X.step ha.2.1 h i j hi ht⟩)
    (fun _ _ _ _ _ hi ⟨X⟩ ↦ ⟨.finalStep hi X⟩) huv σ

end Upq.Angular.Order
