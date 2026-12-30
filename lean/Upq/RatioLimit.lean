import Upq.ScaledLimit
import Mathlib.Tactic.FieldSimp

/-! # Exact order of the quotient of the two endpoint products -/

noncomputable section
open Filter Topology
namespace Upq.Angular
variable {r : ℕ → ℝ} {P : Prop}

theorem power_limit (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0) (m n : ℕ) :
    FiniteLimit P (fun k ↦ (r k)^m / (r k)^n) ↔ n ≤ m ∧ (P → n < m) := by
  rcases lt_trichotomy n m with h|h|h
  · refine iff_of_true (FiniteLimit.vanishing P ?_) ⟨h.le,fun _ ↦ h⟩
    have ht := hr.pow (m-n)
    rw [zero_pow (by omega : m-n ≠ 0)] at ht
    exact ht.congr (fun k ↦ pow_sub₀ _ (hn k) h.le)
  · subst m
    have he : (fun k ↦ (r k)^n / (r k)^n) = fun _ ↦ 1 :=
      funext fun k ↦ div_self (pow_ne_zero _ (hn k))
    rw [he]
    exact ⟨fun he ↦ ⟨le_rfl,fun hp ↦ False.elim (one_ne_zero
      (he.limit tendsto_const_nhds hp))⟩,
      fun h' ↦ ⟨1,tendsto_const_nhds,fun hp ↦ False.elim ((lt_irrefl _) (h'.2 hp))⟩⟩
  · refine iff_of_false ?_ (fun h' ↦ h.not_ge h'.1)
    rintro ⟨a,ha,_⟩
    have ht := ha.mul (hr.pow (n-m))
    rw [zero_pow (by omega : n-m ≠ 0),mul_zero] at ht
    have he (k) : (r k)^m / (r k)^n * (r k)^(n-m) = 1 := by
      rw [pow_sub₀ _ (hn k) h.le]
      have hk := hn k
      field_simp
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (ht.congr he))

def CountBound (P : Prop) (D : Rows) (s : ℤ) :=
  occurrences D s ≤ occurrences D (s-1)+1 ∧ (P → occurrences D s ≤ occurrences D (s-1))

theorem ratio_limit (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0) (D : Rows) (s : ℤ) :
    FiniteLimit P (fun k ↦ r k * ratio D (s+r k)) ↔ CountBound P D s := by
  obtain ⟨hf,hf'⟩ := residual_regular (endpoints D) (s-1)
  obtain ⟨hg,hg'⟩ := residual_regular (endpoints D) s
  have ht := ((hf.tendsto _).comp hr).div ((hg.tendsto _).comp hr) hg'
  have he : (fun k ↦ r k * ratio D (s+r k)) = fun k ↦
      ((r k)^(occurrences D (s-1)+1) / (r k)^occurrences D s) *
        ((residual (endpoints D) (s-1) ∘ r) / (residual (endpoints D) s ∘ r)) k := by
    ext k
    rw [ratio_factor,pow_succ,Pi.div_apply,Function.comp_apply,Function.comp_apply,
      div_mul_div_comm]
    simp only [div_eq_mul_inv]
    ring
  rw [he,FiniteLimit.mul_iff ht (div_ne_zero hf' hg'),power_limit hr hn,CountBound,
    Nat.lt_succ_iff]

end Upq.Angular
