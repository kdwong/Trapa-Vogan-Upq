import Upq.PrependRow
import Upq.Portion

/-! # Removing the actual first angular row of a presentation -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
open Multiset
variable {x : Row} {k : Fin (n+1)}

theorem split_head (B : Order (n+1)) :
    ∃ (A : Order n) (x : Row) (k : Fin (n+1)), B = A.prepend x k := by
  let k := B.σ.symm 0
  have hk : B.σ k = 0 := B.σ.apply_symm_apply 0
  have h (i : Fin n) : ∃ j : Fin n, j.succ = B.σ (k.succAbove i) := by
    apply Fin.exists_succ_eq.mpr
    rw [← hk]
    exact B.σ.injective.ne (Fin.succAbove_ne k i)
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j he
    apply Fin.succAbove_right_injective (p := k)
    apply B.σ.injective
    rw [← hf,← hf,he]
  let σ := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hi,rfl⟩)
  let A : Order n := ⟨B.row ∘ Fin.succ,σ⟩
  have hr : (A.prepend (B.row 0) k).row = B.row := by
    funext i
    induction i using Fin.cases with
    | zero => rw [prepend_zero]
    | succ i => rw [prepend_old]; rfl
  have he : (A.prepend (B.row 0) k).σ = B.σ := by
    apply Equiv.ext
    intro i
    rcases k.eq_self_or_eq_succAbove i with e|⟨j,e⟩
    · rw [e,hk,prepend_new_label]
    · rw [e,prepend_old_label]; exact hf j
  refine ⟨A,B.row 0,k,?_⟩
  exact (congrArg₂ Order.mk hr he).symm

theorem presents_tail (h : (A.prepend x k).Presents (x ::ₘ D)) : A.Presents D := by
  refine ⟨?_,?_,?_⟩
  · have e := h.1
    rw [prepend_rows,Multiset.cons_inj_right] at e
    exact e
  · intro i j hij
    simpa only [prepend_γ,front_old] using h.2.1 (Fin.succ_le_succ_iff.mpr hij)
  · intro i j hij
    have e := h.2.2 ((Fin.succAbove_le_succAbove_iff (p := k)).mpr hij)
    simpa only [Function.comp_apply,prepend_old_label,ν,prepend_old] using e

theorem head_largest (h : (A.prepend x k).Presents D) (i : Fin n) :
    A.γ i ≤ x.γ := by simpa using h.2.1 (Fin.zero_le i.succ)

end Order
end Upq.Angular
