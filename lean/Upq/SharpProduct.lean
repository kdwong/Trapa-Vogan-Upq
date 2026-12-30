import Upq.SharpStep

/-! # The scalar on symmetric and alternating tensors -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Equiv
variable {d : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

include h

theorem list_scalar {l : List (Fin d)} (hl : l.Nodup) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, (∀ i j, i ≠ j → J i j x = x) →
      (l.map fun j ↦ sharp J B j j.val).prod x =
      (c:ℂ) • (l.map fun j ↦ B j.succ j.succ.val).prod x := by
  induction l with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨c,hc,he⟩ := ih hl
    let a : ℝ := i.succ.val
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have he' : (i.val : ℝ) + 1 = a := by simp [a]
    refine ⟨c*(a+1),mul_pos hc (by linarith),?_⟩
    intro x hx
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
    rw [he x hx,map_smul,sharp,Module.End.mul_apply,he',numerical_apply,h.later l hi,
      hx _ _ (Fin.succ_ne_zero _).symm,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_one,mul_smul,add_smul,one_smul,map_add,map_smul]

theorem common_scalar :
    ∃ c : ℝ, 0 < c ∧ ∀ x, (∀ i j, i ≠ j → J i j x = x) →
      products (sharp J B) x =
      (c:ℂ) • (List.ofFn fun i : Fin d ↦ B i.succ i.succ.val).prod x := by
  have he := h.list_scalar (l := List.ofFn _root_.id) (List.nodup_ofFn.mpr Function.injective_id)
  simpa only [List.map_ofFn,Function.comp_id,products] using he

end Fusion
end Upq.Hermitian
