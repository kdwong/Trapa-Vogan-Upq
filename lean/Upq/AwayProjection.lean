import Upq.RootProjection

/-! # Auxiliary coordinates outside a crossing plane -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n m : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V} {t : ℝ}

variable (hl : L.Rational) {k : Fin n}
include hl

theorem exchange_outside (hi : k ≠ i) (hj : k ≠ j) (γ : Weight n) (t : ℝ) (x : L.V) :
    L.defining.exchange γ i j t (L.insertAt k x) = L.insertAt k (L.exchange γ i j t x) := by
  unfold exchange
  apply Hermitian.spectral_map
  intro v
  unfold raise
  split <;> rw [hl.adjoint,hl.defining.adjoint,Module.End.mul_apply,Module.End.mul_apply]
  · rw [insert_action,if_neg hj.symm,add_zero,insert_action,if_neg hi.symm,add_zero]
  · rw [insert_action,if_neg hi.symm,add_zero,insert_action,if_neg hj.symm,add_zero]

theorem outside_component (hi : k ≠ i) (hj : k ≠ j) (γ : Weight n) (t : ℝ) (v : L.Bundle) :
    L.component k (L.defining.exchange γ i j t v) = L.exchange γ i j t (L.component k v) := by
  symm
  unfold exchange
  apply Hermitian.spectral_map
  intro w
  unfold raise
  split <;> rw [hl.adjoint,hl.defining.adjoint,Module.End.mul_apply,Module.End.mul_apply]
  · rw [defining_apply,if_neg hj.symm,add_zero,defining_apply,if_neg hi.symm,add_zero]
  · rw [defining_apply,if_neg hi.symm,add_zero,defining_apply,if_neg hj.symm,add_zero]

theorem head_component (hij : i ≠ j) (ha : γ j ≤ γ i)
    {v : L.Bundle} (hv : v ∈ L.defining.weight (γ+box i)) (hj : L.component j v = 0)
    (ht : 0 < t+diff γ i j/2+1) :
    L.component i (L.defining.exchange (γ+box i) i j (t-1/2) v) =
      L.exchange γ i j t (L.component i v) := by
  have hi : L.component i v ∈ L.weight γ := by
    simpa using (L.defining_weight _ _).mp hv i
  conv_lhs => rw [← L.decompose v,map_sum,map_sum]
  rw [sum_eq_single i,shift_projection hij ha hl hi ht]
  · intro l _ hli
    by_cases hlj : l = j
    · simp [hlj,hj]
    · rw [exchange_outside hl hli hlj,insert_apply,if_neg hli]
  · simp

end Upq.Angular.Space
