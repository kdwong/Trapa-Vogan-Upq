import Upq.PartialPairAction
import Upq.DualSigned

/-! # Coupling to the remaining coordinates in the mixed form -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace Space
variable (M) (e : Fin n → Fin m)
variable {e} {h : ℝ}
variable {w : (M.contragredient.subrank e).Bundle}

def subCoupling (e : Fin n → Fin m) (h : ℝ) : Module.End ℂ (M.contragredient.subrank e).Bundle :=
  (h:ℂ) • 1 - M.subCup e ∘ₗ M.subCap e

theorem subCoupling_apply (e : Fin n → Fin m) (h : ℝ) (w : (M.contragredient.subrank e).Bundle) :
    M.subCoupling e h w = (h:ℂ) • w - M.subCup e (M.subCap e w) := rfl

theorem cap_subCoupling (h : ℝ) (w : (M.contragredient.subrank e).Bundle) :
    M.subCap e (M.subCoupling e h w) = ((h:ℂ)-n) • M.subCap e w := by
  rw [subCoupling_apply,map_sub,map_smul,subCap_cup,sub_smul]

theorem subCoupling_inner (h : ℝ) (x y : (M.contragredient.subrank e).Bundle) :
    ⟪M.subCoupling e h x,y⟫_ℂ = ⟪x,M.subCoupling e h y⟫_ℂ := by
  rw [subCoupling_apply,subCoupling_apply,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,subCup_inner,
    ← inner_conj_symm x (M.subCup e (M.subCap e y)),subCup_inner,inner_conj_symm]

variable {M} (he : Function.Injective e) (hm : M.Rational)
include he hm

theorem subCoupling_H (B : Order n) (h : ℝ) (x : (M.contragredient.subrank e).Bundle) :
    B.H (M.contragredient.subrank e).defining (M.subCoupling e h x) =
    M.subCoupling e h (B.H (M.contragredient.subrank e).defining x) := by
  rw [subCoupling_apply,subCoupling_apply,map_sub,map_smul,subCup_H he hm,subCap_H he hm]

theorem subCoupling_weight {γ : Weight n} (hw : w ∈ (M.contragredient.subrank e).defining.weight γ)
    (h : ℝ) : M.subCoupling e h w ∈ (M.contragredient.subrank e).defining.weight γ := by
  rw [subCoupling_apply]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hw)
    (map_weight (L := M.subrank e) (M := (M.contragredient.subrank e).defining)
      (M.subCup e) (M.subCup_eqv he)
      (map_weight (M := M.subrank e) (M.subCap e) (subCap_eqv he hm) hw))

end Space
end Upq.Angular
