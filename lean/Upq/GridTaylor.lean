import Upq.GridLowest

/-! # Uniqueness from differential equations at a regular point -/

noncomputable section
open MvPolynomial Finset Submodule
namespace Upq.Oscillator.Grid
variable {σ : Type}
open Classical

/-- All partial derivatives of order n vanish at a. -/
def vanishAt (a : σ → ℂ) : ℕ → Submodule ℂ (MvPolynomial σ ℂ)
  | 0 => LinearMap.ker (aeval a).toLinearMap
  | n+1 => ⨅ i, (vanishAt a n).comap (pderiv i).toLinearMap

theorem vanish_succ {a : σ → ℂ} {f : MvPolynomial σ ℂ} {n : ℕ} :
    f ∈ vanishAt a (n+1) ↔ ∀ i, pderiv i f ∈ vanishAt a n := by
  rw [vanishAt,mem_iInf]
  rfl

theorem vanish_zero {a : σ → ℂ} {f : MvPolynomial σ ℂ} :
    f ∈ vanishAt a 0 ↔ eval a f = 0 := by
  rw [vanishAt,LinearMap.mem_ker]
  exact Iff.of_eq (congrArg (· = 0) (congrFun (aeval_eq_eval a) f))

theorem vanishing_orders (a : σ → ℂ) (f : MvPolynomial σ ℂ)
    (h : ∀ n, f ∈ vanishAt a n) : f = 0 := by
  suffices ∀ n : ℕ, ∀ g : MvPolynomial σ ℂ, (∀ m ∈ g.support, m.degree < n) →
      (∀ k, g ∈ vanishAt a k) → g = 0 from
    this (f.totalDegree+1) f (fun m hm ↦ Nat.lt_succ_of_le (le_totalDegree hm)) h
  intro n
  induction n with
  | zero =>
    intro g hg _
    by_contra hn
    obtain ⟨m,hm⟩ := support_nonempty.mpr hn
    exact (Nat.not_lt_zero _ (hg m hm))
  | succ n ih =>
    intro g hg he
    have hd (i : σ) : pderiv i g = 0 := by
      refine ih _ ?_ (fun k ↦ vanish_succ.mp (he (k+1)) i)
      intro m hm
      rw [mem_support_iff,coeff_pderiv] at hm
      have H := hg _ (mem_support_iff.mpr (left_ne_zero_of_mul hm))
      rw [map_add,Finsupp.degree_single] at H
      omega
    have hc : g = C (coeff 0 g) := by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      have h' : ∃ i, m i ≠ 0 := by
        by_contra! h'
        exact hm (Finsupp.ext h')
      obtain ⟨i,hi⟩ := h'
      have hs : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have h₀ := coeff_pderiv (i := i) g (m - Finsupp.single i 1)
      rw [hd,coeff_zero,tsub_add_cancel_of_le hs] at h₀
      simpa [coeff_C,hm,Ne.symm hm] using
        (eq_zero_of_ne_zero_of_mul_right_eq_zero (by norm_cast) h₀.symm)
    have h₀ := vanish_zero.mp (he 0)
    calc
      _ = C (coeff 0 g) := hc
      _ = 0 := by rw [hc,eval_C] at h₀; rw [h₀,map_zero]

end Upq.Oscillator.Grid
end
