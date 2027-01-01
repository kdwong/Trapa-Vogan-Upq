import Upq.Aq.AxialOrder

/-! # Half the trace of the isotropic parabolic on its nilradical -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

namespace Axial

/-- Each matrix unit of the nilradical has weight e_i-e_j for
level i strictly below level j. -/
def halfModulus (σ : Perm (Fin q)) (i : AllSlots q h) : ℝ :=
  ((∑ j : AllSlots q h, if level σ i < level σ j then (1:ℝ) else 0) -
    ∑ j : AllSlots q h, if level σ j < level σ i then (1:ℝ) else 0) / 2

theorem extra_modulus (σ : Perm (Fin q)) (i : Fin h) :
    halfModulus σ (rest i) = 0 := by
  have h₁ (j : Fin q) : ((σ.symm j).val:ℤ) < q := by omega
  have h₂ (j : Fin q) : (q:ℤ) < 2*q - (σ.symm j).val := by omega
  simp [halfModulus,Fintype.sum_sum_type,level,h₁,h₂,
    fun j ↦ (h₁ j).not_gt,fun j ↦ (h₂ j).not_gt]

variable (a : Axial p q h) (σ : Perm (Fin q))

private theorem strict_line {i j : AllSlots q h} (he : level σ i ≠ q ∨ level σ j ≠ q) :
    level σ i < level σ j ↔ a.order σ j < a.order σ i := by
  constructor
  · intro hl
    apply lt_of_not_ge
    intro h
    rcases h.eq_or_lt with h|h
    · exact hl.ne (congrArg (level σ) ((a.order σ).injective h))
    rcases a.lower σ h with h|⟨u,v,rfl,rfl,_⟩
    · exact h.not_gt hl
    exact lt_irrefl _ hl
  intro h
  rcases a.lower σ h with h|⟨u,v,rfl,rfl,_⟩
  · exact h
  exact False.elim ((not_or.mpr ⟨not_not.mpr rfl,not_not.mpr rfl⟩) he)

theorem line_modulus (i : AllSlots q h) (hi : level σ i ≠ q) :
    halfModulus σ i = -rho (p+q) (a.order σ i) := by
  let u := a.order σ i
  have h₁ (j) : level σ i < level σ j ↔ a.order σ j < u := a.strict_line σ (.inl hi)
  have h₂ (j) : level σ j < level σ i ↔ u < a.order σ j := a.strict_line σ (.inr hi)
  have hu := u.isLt
  rw [halfModulus]
  simp only [h₁,h₂]
  rw [(a.order σ).sum_comp (fun k ↦ if k < u then (1:ℝ) else 0),
    (a.order σ).sum_comp (fun k ↦ if u < k then (1:ℝ) else 0),← sum_filter,← sum_filter,
    show (univ.filter fun k ↦ k < u) = Iio u by ext; simp,
    show (univ.filter fun k ↦ u < k) = Ioi u by ext; simp,
    sum_const,sum_const,Fin.card_Iio,Fin.card_Ioi,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub (by omega),Nat.cast_sub (by omega),rho]
  dsimp only [u]
  push_cast
  ring

include a

theorem pos_modulus (i : Fin q) :
    halfModulus (h := h) σ (pos i) = rho q (σ.symm i) + (p:ℝ)/2 := by
  have hh := i.isLt
  rw [a.line_modulus σ _ (by simp only [level]; omega)]
  change -rho (p+q) (a.place σ (pos i)) = _
  simp only [rho,place]
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem neg_modulus (i : Fin q) :
    halfModulus (h := h) σ (neg i) = -rho q (σ.symm i) - (p:ℝ)/2 := by
  rw [a.line_modulus σ _ (by simp only [level]; omega)]
  change -rho (p+q) (a.place σ (neg i)) = _
  simp only [rho,place]
  push_cast
  ring

end Axial
end Upq.Aq.Pf.Isotropic

end
