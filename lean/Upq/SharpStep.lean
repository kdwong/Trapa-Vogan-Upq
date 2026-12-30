import Upq.SharpFamily

/-! # Induction step in Lemma 7.4 -/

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
theorem step [FiniteDimensional ℂ V] : Fusion (H * B 0 0) (tail J) (sharp J B) := by
  refine ⟨h.tail_permutations,h.positive _,fun i j ↦ h.new_swap
    (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm,
    fun i t ↦ h.new_adj (Fin.succ_ne_zero i).symm (t+1),?_,h.sharp_cont,h.sharp_regular,
    h.sharp_action,?_⟩
  · intro i
    rw [sharp,zero_add,numerical_one,← mul_assoc]
    exact (h.two (Fin.succ_ne_zero i).symm).nonnegative
  · intro i j hij s t v
    have hh := h.sharp_exchange (Fin.succ_injective _ |>.ne hij)
      (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (s+1) (t+1) v
    rw [add_sub_add_right_eq_sub] at hh
    exact hh

def products (B : Fin d → ℝ → Module.End ℂ V) :=
  (List.ofFn fun i : Fin d ↦ B i i.val).prod

theorem later {i : Fin d} (l : List (Fin d)) (hi : i ∉ l) (x : V) :
    J 0 i.succ ((l.map fun j ↦ B j.succ j.succ.val).prod x) =
      (l.map fun j ↦ B j.succ j.succ.val).prod (J 0 i.succ x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
    rw [h.away (Fin.succ_ne_zero j) (Fin.succ_injective _ |>.ne (Ne.symm hi.1)),ih hi.2]

end Fusion
end Upq.Hermitian
