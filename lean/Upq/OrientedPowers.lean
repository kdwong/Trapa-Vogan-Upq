import Upq.OrientedSwap
import Upq.ExchangeSymmetry
import Upq.PowersPairing

/-! # Matrix coefficients of powers under a single adjacent exchange -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
variable {u v : Weight n} {x y : L.Bundle}

theorem oriented_powers (A : Order n) (hg : u + v = A.γ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) (hi : i.val+1 = j.val)
    (ht : orientationRadius u v (σ j) ≤ orientationRadius u v (σ i)) (hl : L.Rational)
    (hx : x ∈ L.defining.weight A.γ)
    (fx : ∀ t, L.defining.exchange A.γ (σ i) (σ j) t x = x)
    (fy : ∀ t, L.defining.exchange A.γ (σ i) (σ j) t y = y)
    (z : ℝ) (m : ℕ) :
    ⟪((A.reorder σ).oriented L u v z ^ m) x,y⟫_ℂ =
    ⟪((A.reorder (σ * Equiv.swap i j)).oriented L u v z ^ m) x,y⟫_ℂ := by
  let t := orientationRadius u v (σ i) - orientationRadius u v (σ j)
  have hp (k : ℕ) :
      L.defining.exchange A.γ (σ i) (σ j) t (((A.reorder σ).oriented L u v z ^ k) x) =
      ((A.reorder (σ * Equiv.swap i j)).oriented L u v z ^ k) x := by
    induction k with
    | zero => simp only [pow_zero,Module.End.one_apply,fx]
    | succ k ih =>
      have h := Hermitian.powers_mem
        (fun _ ↦ (A.reorder σ).oriented_weight u v z hl) hx k
      rw [pow_succ',pow_succ' ((A.reorder (σ * Equiv.swap i j)).oriented L u v z),
        Module.End.mul_apply,Module.End.mul_apply,A.oriented_swap hg σ i j hi ht hl h,ih]
  rw [← hp m,L.defining.exchange_symmetric,fy]

theorem swap_moments (A : Order n) (hg : u + v = A.γ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) (hi : i.val+1 = j.val) (hl : L.Rational)
    (hx : x ∈ L.defining.weight A.γ)
    (fix : ∀ t, L.defining.exchange A.γ (σ i) (σ j) t x = x ∧
      L.defining.exchange A.γ (σ i) (σ j) t y = y)
    (rev : ∀ t, L.defining.exchange A.γ (σ j) (σ i) t x = x ∧
      L.defining.exchange A.γ (σ j) (σ i) t y = y)
    (z : ℝ) (m : ℕ) :
    ⟪((A.reorder σ).oriented L u v z ^ m) x,y⟫_ℂ =
    ⟪((A.reorder (σ * Equiv.swap i j)).oriented L u v z ^ m) x,y⟫_ℂ := by
  rcases le_total (orientationRadius u v (σ j)) (orientationRadius u v (σ i)) with ht|ht
  · exact A.oriented_powers hg σ i j hi ht hl hx (fun t ↦ (fix t).1) (fun t ↦ (fix t).2) z m
  have h := A.oriented_powers hg (σ * Equiv.swap i j) i j hi (by simpa using ht)
    hl hx (y := y) (fun t ↦ by simpa using (rev t).1) (fun t ↦ by simpa using (rev t).2) z m
  simpa [mul_assoc] using h.symm

end Order
end Upq.Angular
