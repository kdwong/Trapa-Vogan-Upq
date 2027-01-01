import Upq.ConeAxes

/-! # The upper compact block in an isotropic basis -/

noncomputable section
open ClassicalFPP Equiv Module

namespace Upq.Aq.Pf.Isotropic.Axial
open Matrix
variable {p q h : ℕ} (a : Axial p q h) (G : UnitaryPair p q)

theorem yx (i j : Fin q) :
    a.root G (neg i) (pos j) = (2:ℂ)⁻¹ •
      (E G (a.upper i) (a.upper j) + E G (a.upper i) (.inr j) -
        E G (.inr i) (a.upper j) - E G (.inr i) (.inr j)) := by
  simp only [root,matrix,dual,vector,vecMulVec_smul,sub_vecMulVec,vecMulVec_add,
    std,← single_eq_single_vecMulVec_single,map_smul,map_add,map_sub]
  simp only [E,upper,UnitaryMatrixCoordinates.generatorUnit]
  congr 1
  abel

theorem y_extra (i : Fin q) (k : Fin h) :
    a.root G (neg i) (rest k) =
      E G (a.upper i) (a.extra k) - E G (.inr i) (a.extra k) := by
  simp only [root,matrix,dual,vector,sub_vecMulVec,std,← single_eq_single_vecMulVec_single,map_sub]
  rfl

theorem extra_x (k : Fin h) (j : Fin q) :
    a.root G (rest k) (pos j) = (2:ℂ)⁻¹ •
      (E G (a.extra k) (a.upper j) + E G (a.extra k) (.inr j)) := by
  simp only [root,matrix,dual,vector,vecMulVec_smul,vecMulVec_add,
    std,← single_eq_single_vecMulVec_single,map_smul,map_add]
  rfl

end Upq.Aq.Pf.Isotropic.Axial

namespace Upq.Angular.Cone
open Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M : Representations.{0} G.pair}
    {γ : Weight n} {ν μ : Fin n → ℝ} {σ : Perm (Fin n)} {a : Axes p n} {i : Fin n}
    {B : Metric M.V} {f g : M.V →ₗ[ℂ] ℂ} {u : ℕ → ℕ → ℂ}

/-- A level for the entire U(p−n+1,1) block and the original order elsewhere. -/
def joined {h : ℕ} (σ : Perm (Fin n)) (x : AllSlots n h) : ℤ :=
  if Isotropic.level σ x < (n:ℤ)-1 ∨ n+1 < Isotropic.level σ x then 2 * Isotropic.level σ x else 2*n+1

variable {S : Submodule ℂ M.V}

theorem stable_block (hi : (σ.symm i).val + 1 = n)
    (h : ∀ x y, joined σ x = (2*n+1:ℤ) → joined σ y = (2*n+1:ℤ) →
      ∀ v ∈ S, Axial.units a G M x y v ∈ S) :
    Stable (block M a i) S := by
  have hx : joined (h := p-n) σ (pos i) = (2*n+1:ℤ) := by
    rw [joined,if_neg (by simp only [Isotropic.level]; omega)]
  have hy : joined (h := p-n) σ (neg i) = (2*n+1:ℤ) := by
    rw [joined,if_neg (by simp only [Isotropic.level]; omega)]
  have hr (k : Fin (p-n)) : joined σ (rest k) = (2*n+1:ℤ) := by
    rw [joined,if_neg (by simp only [Isotropic.level]; omega)]
  intro k l v hv
  cases k using Fin.cases <;> cases l using Fin.cases
  · change M.action (Axial.E G (Axial.upper a i) (Axial.upper a i)) v ∈ S
    have he : Axial.E G (Axial.upper a i) (Axial.upper a i) = (2:ℂ)⁻¹ •
        (Axial.root a G (pos i) (pos i) + Axial.root a G (pos i) (neg i) +
         Axial.root a G (neg i) (pos i) + Axial.root a G (neg i) (neg i)) := by
      rw [Axial.xx,Axial.xy,Axial.yx,Axial.yy]; module
    rw [he,map_smul,map_add,map_add,map_add,LinearMap.smul_apply,
      LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply]
    exact S.smul_mem _ (S.add_mem (S.add_mem (S.add_mem (h _ _ hx hx _ hv)
      (h _ _ hx hy _ hv)) (h _ _ hy hx _ hv)) (h _ _ hy hy _ hv))
  · rename_i j
    change M.action (Axial.E G (Axial.upper a i) (Axial.extra a j)) v ∈ S
    have he : Axial.E G (Axial.upper a i) (Axial.extra a j) = (2:ℂ)⁻¹ •
        (Axial.root a G (pos i) (rest j) + Axial.root a G (neg i) (rest j)) := by
      rw [Axial.x_extra,Axial.y_extra]; module
    rw [he,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply]
    exact S.smul_mem _ (S.add_mem (h _ _ hx (hr j) _ hv) (h _ _ hy (hr j) _ hv))
  · rename_i j
    change M.action (Axial.E G (Axial.extra a j) (Axial.upper a i)) v ∈ S
    have he : Axial.E G (Axial.extra a j) (Axial.upper a i) =
        Axial.root a G (rest j) (pos i) + Axial.root a G (rest j) (neg i) := by
      rw [Axial.extra_x,Axial.extra_y]; module
    rw [he,map_add,LinearMap.add_apply]
    exact S.add_mem (h _ _ (hr j) hx _ hv) (h _ _ (hr j) hy _ hv)
  rename_i j r
  have hh := h _ _ (hr j) (hr r) _ hv
  rw [Axial.units,Axial.extra_extra] at hh
  exact hh

end Upq.Angular.Cone
end
