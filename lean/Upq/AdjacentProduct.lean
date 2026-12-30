import Upq.FusionPositive

/-! # Preservation of the symmetry in two adjacent positions -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Equiv
variable {d : ℕ} {H : Module.End ℂ V}

namespace Fusion
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    (h : Fusion H J B)

variable {i j : Fin d} {x : V}

theorem split_adjacent (he : i.val+1 = j.val) :
    ∃ l r : List (Fin d), List.finRange d = l ++ i :: j :: r := by
  let t := List.finRange d
  have hi : i.val < t.length := by simp [t]
  have hj : j.val < t.length := by simp [t]
  have ei : t[i.val] = i := by apply Fin.ext; rw [List.getElem_finRange]; rfl
  have ej : t[j.val] = j := by apply Fin.ext; rw [List.getElem_finRange]; rfl
  refine ⟨t.take i.val,t.drop (j.val+1),?_⟩
  have hh := (List.take_append_drop i.val t).symm
  rwa [List.drop_eq_getElem_cons hi,he,List.drop_eq_getElem_cons hj,ei,ej] at hh

theorem split_adjacent_disjoint (he : i.val+1 = j.val) :
    ∃ l r : List (Fin d), List.finRange d = l ++ i :: j :: r ∧
      i ∉ l ∧ j ∉ l ∧ i ∉ r ∧ j ∉ r ∧ i ≠ j := by
  obtain ⟨l,r,h⟩ := split_adjacent he
  have hn := List.nodup_finRange d
  rw [h,List.nodup_append] at hn
  have hr := hn.2.1
  rw [List.nodup_cons,List.mem_cons,not_or,List.nodup_cons] at hr
  exact ⟨l,r,h,(fun h' ↦ hn.2.2 i h' i (by simp) rfl),
    (fun h' ↦ hn.2.2 j h' j (by simp) rfl),hr.1.2,hr.2.1,hr.1.1⟩

include h
theorem fixed_away {l : List (Fin d)} (hi : i ∉ l) (hj : j ∉ l)
    (hx : J i j x = x) : J i j ((l.map fun k ↦ B k k.val).prod x) =
    (l.map fun k ↦ B k k.val).prod x := by
  induction l with
  | nil => exact hx
  | cons k l ih =>
    rw [List.mem_cons,not_or] at hi hj
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
    rw [h.away (Ne.symm hi.1) (Ne.symm hj.1),ih hi.2 hj.2]

theorem fixed_pair (he : i.val+1 = j.val) (hx : J i j x = x) :
    J i j (B i i.val (B j j.val x)) = B i i.val (B j j.val x) := by
  have hn : i ≠ j := by omega
  have hh := h.exchange i j hn i.val j.val x
  have ht : (i.val:ℝ) - j.val = -1 := by rw [← he]; push_cast; ring
  rw [ht,numerical_apply,numerical_apply,Complex.ofReal_neg,Complex.ofReal_one,
    neg_smul,neg_smul,one_smul,one_smul,hx,neg_add_cancel,map_zero,map_zero] at hh
  exact (neg_add_eq_zero.mp hh).symm

end Fusion
end Upq.Hermitian
