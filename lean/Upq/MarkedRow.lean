import Upq.AdjoinAt

/-! # Removing one occurrence from the two orders -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order
open Multiset

theorem mark (h : B.Presents (x ::ₘ D)) :
    ∃ (A : Order n) (j k : Fin (n+1)), A.Presents D ∧ B = A.adjoinAt x j k := by
  have hx : x ∈ B.rows := h.1.symm ▸ mem_cons_self x D
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hx
  let k := B.σ.symm j
  have hk : B.σ k = j := B.σ.apply_symm_apply j
  have hs (i : Fin n) : ∃ l : Fin n, j.succAbove l = B.σ (k.succAbove i) := by
    apply Fin.exists_succAbove_eq_iff.mpr
    exact (B.σ.injective.ne (Fin.succAbove_ne k i)).trans_eq hk
  choose f hf using hs
  have hi : Function.Injective f := by
    intro i l he
    apply Fin.succAbove_right_injective (p := k)
    apply B.σ.injective
    rw [← hf,← hf,he]
  let σ := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hi,rfl⟩)
  let A : Order n := ⟨B.row ∘ j.succAbove,σ⟩
  have hr : (A.adjoinAt x j k).row = B.row := by
    funext i
    rcases j.eq_self_or_eq_succAbove i with e|⟨l,e⟩
    · rw [e,adjoin_new,hj]
    · rw [e,adjoin_old]; rfl
  have he : (A.adjoinAt x j k).σ = B.σ := by
    apply Equiv.ext
    intro i
    rcases k.eq_self_or_eq_succAbove i with e|⟨l,e⟩
    · rw [e,hk,adjoin_label]
    · rw [e,adjoin_labels]; exact hf l
  have hb : B = A.adjoinAt x j k := (congrArg₂ Order.mk hr he).symm
  refine ⟨A,j,k,⟨?_,?_,?_⟩,hb⟩
  · have hd := h.1
    rw [hb,adjoin_rows,Multiset.cons_inj_right] at hd
    exact hd
  · intro i l hil
    exact h.2.1 ((Fin.succAbove_le_succAbove_iff (p := j)).mpr hil)
  · intro i l hil
    have hd := h.2.2 ((Fin.succAbove_le_succAbove_iff (p := k)).mpr hil)
    simp only [Function.comp_apply,ν,← hf] at hd
    exact hd

end Order
end Upq.Angular
