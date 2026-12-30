import Upq.PlanePolynomial
import Upq.ExchangeSymmetry
import Upq.AdjacentSwaps
import Upq.UpperTriangle
import Upq.OffEndpoints

/-! # The diagonal coefficient of P⁻¹ is independent of the inducing order -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {γ : Weight n} {A : Order n} {w : L.Bundle}
namespace Order
variable {z : ℝ}

def Off (A : Order n) (z : ℝ) :=
  (∀ i, z ≠ (A.upperEnd i : ℝ)) ∧ (∀ i, z ≠ (A.lowerEnd i : ℝ))

theorem Off.injective (hz : A.Off z) (L : Space n) :
    Function.Injective (A.P L z) := P_injective L hz.1 hz.2

theorem Off.solve (hz : A.Off z) (hl : L.Rational) (hw : w ∈ L.defining.weight A.γ) :
    ∃ x ∈ L.defining.weight A.γ, A.P L z x = w := by
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (hz.injective L) w
  exact ⟨x,preimage_stable (hz.injective L) _ (fun _ ↦ A.P_weight hl z) (hx.symm ▸ hw),hx⟩

theorem Off.change (hz : A.Off z) (σ) : (A.reorder σ).Off z := hz

theorem scalar_exchange (ha : Antitone A.γ) (hl : L.Rational)
    (hw : w ∈ L.defining.weight A.γ) (hk : ∀ i j, i < j → L.defining.E i j w = 0)
    (hz : A.Off z) (x : Equiv.Perm (Fin n) → L.Bundle)
    (hx : ∀ σ, x σ ∈ L.defining.weight A.γ) (he : ∀ σ, (A.reorder σ).P L z (x σ) = w)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) (hi : i.val+1 = j.val)
    (ht : A.ν (σ j) ≤ A.ν (σ i)) :
    ⟪w,x σ⟫_ℂ = ⟪w,x (σ * Equiv.swap i j)⟫_ℂ := by
  have hne : σ i ≠ σ j := σ.injective.ne (by omega)
  have h := A.polynomial_swap σ i j hi ht hl (hx σ) z
  rw [he,Space.highest_fixed hl.defining ha hw hk hne] at h
  have h' := ((hz.change _).injective L) (h.symm.trans (he _).symm)
  rw [← h',Space.highest_projection hl.defining ha hw hk hne]

theorem scalar_order (ha : Antitone A.γ) (hl : L.Rational)
    (hw : w ∈ L.defining.weight A.γ) (hk : ∀ i j, i < j → L.defining.E i j w = 0)
    (hz : A.Off z) {y : L.Bundle} (hy : A.P L z y = w) :
    (⟪w,y⟫_ℂ).re = ∑ i, L.mass w i * (entry A.upperEnd z i * entry A.lowerEnd z i) := by
  choose x hx he using fun σ ↦ (hz.change σ).solve hl hw
  have heq (σ) (i j : Fin n) (h : i.val+1 = j.val) :
      ⟪w,x σ⟫_ℂ = ⟪w,x (σ * Equiv.swap i j)⟫_ℂ := by
    rcases le_total (A.ν (σ j)) (A.ν (σ i)) with ht|ht
    · exact scalar_exchange ha hl hw hk hz x hx he σ i j h ht
    have ht' : A.ν ((σ * Equiv.swap i j) j) ≤ A.ν ((σ * Equiv.swap i j) i) := by
      simpa using ht
    have hs := scalar_exchange ha hl hw hk hz x hx he _ i j h ht'
    simpa [mul_assoc] using hs.symm
  have hy' : y = x A.σ := hz.injective L (hy.trans (he A.σ).symm)
  rw [hy',adjacent_swaps (fun σ ↦ ⟪w,x σ⟫_ℂ) heq A.σ]
  exact angular_scalar hl hk hz.1 hz.2 (he 1)

end Order
end Upq.Angular
