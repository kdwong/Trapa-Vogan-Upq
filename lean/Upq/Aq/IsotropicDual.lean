import Upq.Aq.IsotropicInvariant
import Upq.ExchangeCharacter

/-! # The character on the product of the two inducing lines -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

open Axial RationalComodule Representations
variable {a : Axial p n h} {f : M.V →ₗ[ℂ] ℂ} {g : N.V →ₗ[ℂ] ℂ}
  (hf : Fibre.Map σ (a.units G M) (lineAction h σ γ ν) f)
  (hg : Fibre.Map σ (a.units G N) (lineAction h σ γ (-ν)) g)

local notation "I" => AllSlots n h
local notation "τ" => G.context.conjugation

theorem sum_weights (a : Axial p n h) (i : I) :
    -conj (lineWeight h σ γ ν (theta i)) + lineWeight h σ γ (-ν) i =
      2 * (halfModulus σ i : ℂ) := by
  rcases i with (i|i)|i
  · have hρ : halfModulus (h := h) σ (neg i) = -halfModulus (h := h) σ (pos i) := by
      rw [a.neg_modulus,a.pos_modulus]; ring
    simp only [theta,lineWeight,Fibre.eigenvalue,Sum.elim_inl,Sum.elim_inr,hρ,
      Pi.smul_apply,Pi.neg_apply,two_smul,Complex.conj_ofReal]
    push_cast; ring
  · have hρ : halfModulus (h := h) σ (neg i) = -halfModulus (h := h) σ (pos i) := by
      rw [a.neg_modulus,a.pos_modulus]; ring
    simp only [theta,lineWeight,Fibre.eigenvalue,Sum.elim_inl,Sum.elim_inr,hρ,
      Pi.smul_apply,Pi.neg_apply,two_smul,Complex.conj_ofReal]
    push_cast; ring
  simp [theta,lineWeight,extra_modulus]

include hf in
theorem conjugate_diagonal (i : I) (x : M.V) :
    f (M.action ((τ).lie (a.root G i i)) x) = -(lineWeight h σ γ ν (theta i) * f x) := by
  have e := a.conjugate_root G i i
  rw [← smul_neg] at e
  rw [smul_right_injective _ (scale_ne i) e,map_neg,LinearMap.neg_apply,map_neg]
  exact congrArg Neg.neg ((character_iff.mp hf).diagonal _ _)

include hf in
theorem conjugate_off (i j : I) (hn : i ≠ j) (hl : level σ i ≤ level σ j) (x : M.V) :
    f (M.action ((τ).lie (a.root G i j)) x) = 0 := by
  have ht : level σ (theta j) ≤ level σ (theta i) := by rw [theta_level,theta_level]; omega
  have he : theta j ≠ theta i := by
    intro e
    apply hn.symm
    simpa only [theta_sq] using congrArg theta e
  apply smul_right_injective ℂ (scale_ne i)
  dsimp only
  rw [smul_zero,← map_smul,← LinearMap.smul_apply,← map_smul,conjugate_root,
    map_neg,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,map_neg,map_smul]
  change -(scale j • f (a.units G M (theta j) (theta i) x)) = _
  rw [(character_iff.mp hf).off _ _ he ht,smul_zero,neg_zero]

end Upq.Aq.Pf.Isotropic
end
