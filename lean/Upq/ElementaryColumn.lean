import Upq.Rebase
import Upq.PureTensor

/-! # Evaluation on elementary tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

variable (L)

theorem elementary_cons (i : Fin n) (a : Indices d n) (v : L.V) :
    L.elementary (Fin.cons i a) v = (L.power d).insertAt i (L.elementary a v) := by
  rw [elementary_next,Fin.cons_zero,Fin.tail_cons]

theorem elementary_entry (a c : Indices d n) (v : L.V) :
    L.entry a (L.elementary c v) = if a = c then v else 0 := by
  induction d with
  | zero => rw [if_pos (Subsingleton.elim _ _)]; rfl
  | succ d ih =>
    rw [entry_next,elementary_next,insert_apply]
    split
    · rename_i h
      have e : Fin.tail a = Fin.tail c ↔ a = c := by
        refine ⟨fun he ↦ ?_,by rintro rfl; rfl⟩
        exact (Fin.cons_self_tail a).symm.trans (by rw [← h,he,Fin.cons_self_tail])
      simp only [ih,e]
    · rename_i h
      rw [map_zero,if_neg (by rintro rfl; contradiction)]

theorem rebase_elementary (i : Fin n) (a : Indices d n) (v : L.V) :
    L.rebase d (L.elementary (Fin.cons i a) v) =
      L.defining.elementary a (L.insertAt i v) := by
  apply L.defining.entries_ext
  intro c
  rw [rebase_entry,elementary_entry]
  apply L.bundle_ext
  intro j
  rw [column_apply,entry_cons,elementary_cons,insert_apply]
  split
  · subst j
    rw [elementary_entry,apply_ite (L.component i),insert_apply,if_pos rfl,map_zero]
  · rename_i h
    rw [map_zero,apply_ite (L.component j),insert_apply,if_neg h,map_zero,ite_self]

end Upq.Angular.Space
