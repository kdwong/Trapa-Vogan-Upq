import Upq.Aq.IsotropicTrace

/-! # The differential identity for a density on the isotropic flag variety -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

namespace Axial
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable (a : Axial p n h) (G : UnitaryPair p n)
local notation "I" => AllSlots n h

variable {a G}

/-- A functional on the Lie algebra restricting to a multiple of the
trace of the parabolic action on its nilradical. -/
def Density (a : Axial p n h) (G : UnitaryPair p n) (σ : Perm (Fin n))
    (F : G.g →ₗ[ℂ] ℂ) (z : ℂ) : Prop :=
  ∀ i j, level σ i ≤ level σ j → F (a.root G i j) =
    if i = j then 2 * (halfModulus σ i : ℂ) * z else 0

variable {F : G.g →ₗ[ℂ] ℂ} {z : ℂ} (hf : Density a G σ F z)

include hf in
theorem Density.compact (i j : I) (hij : level σ j < level σ i) :
    F (a.compactRoot G i j) = F (a.root G i j) := by
  have ht : level σ (theta i) < level σ (theta j) := by
    rw [theta_level,theta_level]; omega
  rw [compactRoot,map_add,hf _ _ ht.le,if_neg (fun e ↦ ht.ne (congrArg (level σ) e)),add_zero]

include hf in
theorem Density.expand (Z : G.g) :
    F Z = (∑ i, 2 * (halfModulus σ i : ℂ) * a.entries G Z i i) * z +
      ∑ i, ∑ j, if level σ j < level σ i then
        a.entries G Z i j * F (a.compactRoot G i j) else 0 := by
  conv_lhs => rw [a.expansion G Z]
  rw [map_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  conv_rhs =>
    lhs
    rw [← Fintype.sum_ite_eq i (fun j : I ↦ 2 * (halfModulus σ i : ℂ) * a.entries G Z i j * z)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_smul,smul_eq_mul]
  by_cases hij : level σ j < level σ i
  · rw [if_pos hij,hf.compact i j hij,if_neg (fun e ↦ hij.ne (congrArg (level σ) e.symm)),zero_add]
  rw [if_neg hij,add_zero,hf i j (le_of_not_gt hij)]
  split <;> ring

include hf in
theorem Density.identity (Z : G.g) :
    F Z = ∑ i, ∑ j, if level σ j < level σ i then
      a.entries G ⁅a.compactRoot G i j,Z⁆ i j * z +
      a.entries G Z i j * F (a.compactRoot G i j) else 0 := by
  rw [hf.expand,← a.divergence G σ Z]
  simp only [filter_add,sum_add_distrib,sum_mul,ite_mul,zero_mul]

end Axial
end Upq.Aq.Pf.Isotropic
end
