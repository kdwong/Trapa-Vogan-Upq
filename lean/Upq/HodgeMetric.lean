import Upq.ComplementCount

/-! # The inner product under the complementary exterior power identification -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space (n+1))
open scoped Classical

theorem volume_unit {a : Indices n n} (h : Function.Injective a) :
    conj (volume a) * volume a = 1 := by
  let σ := Equiv.ofBijective a (Finite.injective_iff_bijective.mp h)
  have e : volume a = parity σ := volume_perm σ
  rcases parity_cases σ with he|he <;> simp [e,he]

theorem hodge_pair (a : Indices n (n+1)) (k : Fin (n+1)) (x y : L.Bundle) :
    ⟪volume (Fin.cons k a) • L.component k x,L.entry a (L.hodge y)⟫_ℂ =
      (if Function.Injective (Fin.cons k a : Indices (n+1) (n+1)) then (1:ℂ) else 0) *
        ⟪L.component k x,L.component k y⟫_ℂ := by
  split
  · rename_i hk
    rw [hodge_entry,inner_sum,sum_eq_single k,inner_smul_left,inner_smul_right,
      ← mul_assoc,volume_unit hk]
    · intro j _ hj
      rw [volume_zero (show ¬Function.Injective (Fin.cons j a : Indices (n+1) (n+1)) from
        fun h ↦ hj (complement_unique h hk)),zero_smul,inner_zero_right]
    · simp
  · rename_i hk
    rw [volume_zero hk,zero_smul,inner_zero_left,zero_mul]

theorem hodge_inner (x y : L.Bundle) :
    ⟪L.hodge x,L.hodge y⟫_ℂ =
      (completions (0 : Fin (n+1)):ℂ) * ⟪x,y⟫_ℂ := by
  rw [L.power_inner,L.bundle_inner,mul_sum]
  simp only [L.hodge_entry _ x,sum_inner,L.hodge_pair]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_mul,completions_eq 0 i,completions]
  push_cast
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  split <;> simp

end Upq.Angular.Space
