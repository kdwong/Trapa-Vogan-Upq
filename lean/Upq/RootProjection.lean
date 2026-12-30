import Upq.ShiftProjection

/-! # Projection through a single shifted exchange -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n m : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V} {t : ℝ}

variable (hij : i ≠ j) (ha : γ j ≤ γ i) (hl : L.Rational)
include hij ha hl

theorem shift_projection_zero (hx : L.String γ i j 0 x) (t : ℝ) :
    L.component i (L.defining.exchange (γ+box i) i j (t-1/2) (L.insertAt i x)) =
      L.exchange γ i j t x := by
  have he := hx.2
  rw [hl.casimir_of_le ha,Module.End.mul_apply,show level _ 0 = 0 by simp [level],
    Nat.cast_zero,zero_smul] at he
  have hv : L.E i j x = 0 := inner_self_eq_zero (𝕜 := ℂ) |>.mp (by
    rw [hl.hermitian,he,inner_zero_right])
  have hw : L.defining.raise (γ+box i) i j (L.insertAt i x) = 0 := by
    rw [raise,if_pos (shift_gap hij ha).1,insert_action,hv,if_neg hij.symm,map_zero,add_zero]
  rw [exchange_fixed _ _ _ _ _ _ hw,insert_apply,if_pos rfl,hx.exchange,scalar_zero,
    Complex.ofReal_one,one_smul]

theorem shift_projection (hx : x ∈ L.weight γ) (ht : 0 < t+diff γ i j/2+1) :
    L.component i (L.defining.exchange (γ+box i) i j (t-1/2) (L.insertAt i x)) =
      L.exchange γ i j t x := by
  obtain ⟨v,hv,he⟩ := hl.strings hij hx
  rw [← hv,map_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro k _
  obtain ⟨l,hh⟩ := he k
  cases l with
  | zero => exact shift_projection_zero hij ha hl hh _
  | succ l => exact shift_projection_succ hij ha hl hh ht

end Upq.Angular.Space
