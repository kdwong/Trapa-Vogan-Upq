import Upq.MarkedRow
import Upq.RadialMap

/-! # Moving the marked row to the first inducing position -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order

theorem to_first (ht : ∀ i : Fin n, i.castSucc < k → x.radius ≤ A.ν (A.σ i)) :
    Nonempty (RadialMap (A.adjoinAt x j k) (A.adjoinAt x j 0)) := by
  induction k using Fin.induction with
  | zero => exact ⟨.refl _⟩
  | succ i ih =>
    have hi := ht i (Fin.castSucc_lt_succ (i := i))
    obtain ⟨Y⟩ := ih (fun l hl ↦ ht l (hl.trans Fin.castSucc_lt_succ))
    let C := A.adjoinAt x j i.succ
    have hr : C.ν (C.σ i.succ) ≤ C.ν (C.σ i.castSucc) := by
      have he := A.adjoin_labels x j i.succ i
      rw [Fin.succAbove_succ_self] at he
      simpa only [C,ν,adjoin_label,he,adjoin_old,adjoin_new] using hi
    have he : C.reorder (C.σ * Equiv.swap i.castSucc i.succ) = A.adjoinAt x j i.castSucc := by
      dsimp only [C]
      rw [adjoin_step]
      rfl
    have hX : Nonempty (RadialMap C (A.adjoinAt x j i.castSucc)) :=
      he ▸ (show Nonempty (RadialMap C (C.reorder (C.σ * Equiv.swap i.castSucc i.succ)))
        from ⟨RadialMap.adjacent C _ _ rfl hr⟩)
    obtain ⟨X⟩ := hX
    exact ⟨X.trans (B := A.adjoinAt x j i.castSucc) rfl Y⟩

theorem Presents.to_first (h : (A.adjoinAt x j k).Presents D) :
    Nonempty (RadialMap (A.adjoinAt x j k) (A.adjoinAt x j 0)) := by
  apply Order.to_first
  intro i hi
  have he := h.2.2 (Fin.succAbove_lt_iff_castSucc_lt k i |>.mpr hi).le
  simpa only [Function.comp_apply,ν,adjoin_labels,adjoin_old,adjoin_label,adjoin_new] using he

end Order
end Upq.Angular
