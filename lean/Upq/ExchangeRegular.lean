import Upq.ExchangeMoments

/-! # Injectivity of a regular adjacent intertwiner -/

noncomputable section
open Finset Module
namespace Upq.Angular.Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {E F H : End ℂ V} {f : V →ₗ[ℂ] ℂ} {d : ℕ}

namespace RootPair

/-- On a stable subspace it suffices to know all the normalized
string coefficients are nonzero. The proof uses local nilpotence and
does not require a Hilbert space completion. -/
theorem detect (h : RootPair E F H f d) {U : Submodule ℂ V}
    (stable : ∀ v ∈ U, F (E v) ∈ U)
    (nil : ∀ v, ∃ n : ℕ, (E^n) v = 0)
    {t : ℝ} (ht : 0 ≤ t) (reg : ∀ l, scalar d l t ≠ 0)
    (hz : ∀ v ∈ U, (∑ᶠ k, (factor (t+d/2+1) k : ℂ) * moment E F f k v) = 0) :
    U ≤ LinearMap.ker f := by
  have main : ∀ n : ℕ, ∀ v ∈ U, (∀ k, n ≤ k → moment E F f k v = 0) →
      ∀ k, moment E F f k v = 0 := by
    intro n
    induction n with
    | zero => exact fun v _ he k ↦ he k (Nat.zero_le _)
    | succ l ih =>
      intro v hv hu
      let w := F (E v) - (level d l : ℂ) • v
      have hw : w ∈ U := U.sub_mem (stable _ hv) (U.smul_mem _ hv)
      have he (k : ℕ) : moment E F f k w =
          moment E F f (k+1) v + ((level d k:ℂ) - level d l) * moment E F f k v := by
        unfold w
        rw [map_sub,map_smul,h.recurrence,smul_eq_mul]
        ring
      have hk := ih w hw (by
        intro k hkl
        rw [he,hu (k+1) (by omega)]
        rcases hkl.eq_or_lt with rfl|h
        · ring
        rw [hu k h]
        ring)
      have eq (k : ℕ) : moment E F f k v =
          (stringFactor d l k : ℂ) * f v := by
        induction k with
        | zero => simp [stringFactor,moment]
        | succ k ih =>
          have hs := hk k
          rw [he,ih] at hs
          rw [stringFactor_step,Complex.ofReal_mul,Complex.ofReal_sub]
          push_cast
          simp only [level,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hs ⊢
          linear_combination hs
      have hh := hz v hv
      rw [finsum_eq_sum_of_support_subset _ (s := range (l+1)) (by
        intro k hm
        apply mem_range.mpr
        by_contra! hle
        exact hm (by simp [hu k hle]))] at hh
      simp_rw [eq,← mul_assoc,← Complex.ofReal_mul] at hh
      rw [← sum_mul,← Complex.ofReal_sum] at hh
      have h₀ := (mul_eq_zero.mp hh).resolve_left (by
        rw [normalized d l t ht]
        exact_mod_cast reg l)
      exact fun k ↦ by rw [eq,h₀,mul_zero]
  intro v hv
  obtain ⟨n,hn⟩ := nil v
  have e := main n v hv (by
    intro k h
    simp [moment,pow_zero_of_le hn h]) 0
  simpa [moment,LinearMap.mem_ker] using e

end RootPair

theorem Pair.regular (P : Pair V) {U : Submodule ℂ V}
    (h : RootPair P.K F H P.f d) (stable : ∀ v ∈ U, F (P.K v) ∈ U)
    (hc : Commute P.F F) (he : ∀ v, P.f (F v) = P.f (P.F v))
    {t : ℝ} (ht : 0 ≤ t) (hr : P.r = t + d/2 + 1)
    (reg : ∀ l, scalar d l t ≠ 0) (hz : U ≤ LinearMap.ker (P.series 0)) :
    U ≤ LinearMap.ker P.f := by
  apply h.detect stable P.finite ht reg
  intro v hv
  have H : P.value 0 v = 0 := hz hv
  unfold value at H
  simp only [zero_add,coeff,LinearMap.smul_apply,LinearMap.comp_apply,
    P.opposite_power hc he,smul_eq_mul,hr] at H
  exact H

end Upq.Angular.Transposition
end
