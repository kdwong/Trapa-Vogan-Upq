import Upq.HighestComponents

/-! # The quantities pᵢ of Lemma 7.2 are constant within angular blocks -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {γ : Weight n} {w : L.Bundle}

theorem Rational.reverse_zero (h : L.Rational) {v : L.V} (hv : v ∈ L.weight γ)
    {i j : Fin n} (he : γ i = γ j) (hk : L.E i j v = 0) : L.E j i v = 0 := by
  have hb := h.bracket i j j i v
  rw [hk,map_zero,sub_zero,if_pos rfl,if_pos rfl,hv i,hv j,he,sub_self] at hb
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [h.hermitian,hb,inner_zero_right]

def mass (L : Space n) (w : L.Bundle) (i : Fin n) : ℝ :=
  (⟪L.component i w,L.component i w⟫_ℂ).re

theorem mass_eq_of_equal (hl : L.Rational) (hw : w ∈ L.defining.weight γ)
    (hk : ∀ i j, i < j → L.defining.E i j w = 0)
    {i j : Fin n} (hij : i < j) (he : γ i = γ j) : L.mass w i = L.mass w j := by
  have h₁ := highest_component hk hij i
  rw [if_pos rfl] at h₁
  have h₂ := congrArg (L.component j) (hl.defining.reverse_zero hw he (hk i j hij))
  rw [L.defining_apply,if_pos rfl,map_zero] at h₂
  have h₃ := hl.hermitian i j (L.component i w) (L.component j w)
  rw [h₁,eq_neg_of_add_eq_zero_left h₂,inner_neg_left,inner_neg_right] at h₃
  exact congrArg Complex.re (neg_injective h₃.symm)

theorem mass_nonzero {j : Fin n} (ha : Antitone γ) (hl : L.Simple (γ-box j))
    (hw : w ∈ L.defining.weight γ) (hk : ∀ i k, i < k → L.defining.E i k w = 0)
    (hn : w ≠ 0) : L.mass w j ≠ 0 := by
  have hh := (greatest_component ha hl hw hk hn).1
  intro h
  apply hh
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  apply Complex.ext
  · exact h
  · exact inner_self_im (𝕜 := ℂ) (x := L.component j w)

end Upq.Angular.Space
