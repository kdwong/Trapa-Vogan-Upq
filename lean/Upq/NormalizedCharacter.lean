import Upq.ExchangeCharacter

/-! # The principal character in the original matrix coordinates -/

noncomputable section
open ClassicalFPP Equiv Module
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Transposition Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M N : Representations.{0} G.pair}
  {γ : Weight n} {ν : Fin n → ℝ} {σ τ : Perm (Fin n)} {i j : Fin n}

namespace Aq.Pf.Isotropic

/-- Evaluation transforms by the character times the square root of
the parabolic modulus. The seven coordinate equations follow by
expressing the roots in the paired orthogonal coordinates. -/
theorem differential_of_covariant {a : Axes p n} {f : M.V →ₗ[ℂ] ℂ}
    (hc : Fibre.Map σ (Axial.units a G M) (lineAction (p-n) σ γ ν) f) :
    a.Differential (G.units M) γ ν σ f := by
  have h := character_iff.mp hc
  constructor
  · intro i v
    have he := h.diagonal (pos i) v
    rw [lineWeight,Fibre.holomorphic a,Axial.units,Axial.xx,map_smul,map_add,map_add,map_add] at he
    exact he
  · intro i v
    have he := h.diagonal (neg i) v
    rw [lineWeight,Fibre.antiholomorphic a,Axial.units,Axial.yy,map_smul,map_add,map_sub,map_sub] at he
    exact he
  · intro i j v
    have he := h.off (pos i) (neg j) (by simp) (by simp only [level]; omega) v
    rw [Axial.units,Axial.xy,map_smul,map_sub,map_add,map_sub] at he
    exact he
  · intro i j hij v
    have hn : i ≠ j := fun e ↦ by subst j; exact (lt_irrefl _ hij)
    have he := h.off (pos i) (pos j) (by simp [hn]) (by simp only [level]; omega) v
    rw [Axial.units,Axial.xx,map_smul,map_add,map_add,map_add] at he
    exact he
  · intro i j hij v
    have hn : i ≠ j := fun e ↦ by subst j; exact (lt_irrefl _ hij)
    have he := h.off (neg i) (neg j) (by simp [hn]) (by simp only [level]; omega) v
    rw [Axial.units,Axial.yy,map_smul,map_add,map_sub,map_sub] at he
    exact he
  · intro i k v
    have he := h.off (pos i) (rest k) (by simp) (by simp only [level]; omega) v
    rw [Axial.units,Axial.x_extra,map_add,LinearMap.add_apply] at he
    exact he
  intro k j v
  have he := h.off (rest k) (neg j) (by simp) (by simp only [level]; omega) v
  rw [Axial.units,Axial.extra_y,map_smul,map_sub,LinearMap.smul_apply,
    LinearMap.sub_apply,map_smul,smul_eq_zero] at he
  exact he.resolve_left (by norm_num)

end Aq.Pf.Isotropic
end Upq
end
