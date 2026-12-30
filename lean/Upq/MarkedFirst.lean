import Upq.MarkedRow
import Upq.PermuteTypes
import Upq.Presentations

/-! # Bringing a distinguished member of a leading angular block to the front -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order

theorem relabel_iff {U V : Order n} :
    (∃ π, U.Relabel V π) ↔ ∀ i, V.row (V.σ i) = U.row (U.σ i) := by
  constructor
  · rintro ⟨π,h⟩ i
    rw [h.pos,h.row]
  · intro h
    refine ⟨U.σ.symm.trans V.σ,fun i ↦ ?_,fun i ↦ ?_⟩
    · simp [h]
    · simp

theorem marked_first (ha : A.Presents D) (hb : AtMost x.γ D)
    (hs : (A.adjoinAt x j k).Presents (x ::ₘ D)) :
    (A.prepend x k).Presents (x ::ₘ D) ∧
    ∃ π, (A.adjoinAt x j k).Relabel (A.prepend x k) π := by
  have h (i) : (A.prepend x k).row ((A.prepend x k).σ i) =
      (A.adjoinAt x j k).row ((A.adjoinAt x j k).σ i) := by
    rcases k.eq_self_or_eq_succAbove i with e|⟨l,e⟩ <;> simp [e]
  refine ⟨⟨by rw [prepend_rows,ha.1],?_,?_⟩,relabel_iff.mpr h⟩
  · rw [prepend_γ]
    exact front_antitone ha.2.1 (fun i ↦ hb _ (ha.1 ▸ A.mem_rows i))
  · intro i l hil
    simp only [Function.comp_apply,ν,h]
    exact hs.2.2 hil

end Order
end Upq.Angular
