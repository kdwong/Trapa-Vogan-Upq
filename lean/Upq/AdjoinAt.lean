import Upq.PrependSwap

/-! # Inserting a marked row at arbitrary angular and radial positions -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order
variable (A) (x) (j k)

def adjoinAt : Order (n+1) where
  row := Fin.insertNth (α := fun _ ↦ Row) j x A.row
  σ := (insertPerm A.σ k).trans (insertPerm 1 j).symm

@[simp] theorem adjoin_new : (A.adjoinAt x j k).row j = x :=
  by simp [adjoinAt]

@[simp] theorem adjoin_old (i : Fin n) :
    (A.adjoinAt x j k).row (j.succAbove i) = A.row i :=
  by simp [adjoinAt]

@[simp] theorem adjoin_label : (A.adjoinAt x j k).σ k = j := by
  simp only [adjoinAt,Equiv.trans_apply,insertPerm_new,Equiv.symm_apply_eq]

@[simp] theorem adjoin_labels (i : Fin n) :
    (A.adjoinAt x j k).σ (k.succAbove i) = j.succAbove (A.σ i) := by
  simp only [adjoinAt,Equiv.trans_apply,insertPerm_old,Equiv.symm_apply_eq,Equiv.Perm.one_apply]

theorem adjoin_rows : (A.adjoinAt x j k).rows = x ::ₘ A.rows := by
  unfold rows
  rw [Fin.univ_succAbove n j,Finset.cons_val,Finset.map_val,Multiset.map_cons,Multiset.map_map,
    adjoin_new]
  congr 2
  funext i
  exact A.adjoin_old x j k i

theorem adjoin_earlier (i l : Fin n) :
    (A.adjoinAt x j k).earlier (j.succAbove i) (j.succAbove l) ↔ A.earlier i l := by
  have hs (i : Fin n) :
      (A.adjoinAt x j k).σ.symm (j.succAbove i) = k.succAbove (A.σ.symm i) := by
    apply (A.adjoinAt x j k).σ.injective
    rw [Equiv.apply_symm_apply,adjoin_labels,Equiv.apply_symm_apply]
  simp only [earlier,hs,Fin.succAbove_lt_succAbove_iff]

theorem adjoin_first (i : Fin n) : (A.adjoinAt x j 0).earlier j (j.succAbove i) := by
  rw [earlier,Equiv.symm_apply_eq _ |>.mpr (A.adjoin_label x j 0).symm]
  apply Fin.pos_of_ne_zero
  rw [Ne,Equiv.symm_apply_eq,adjoin_label]
  exact Fin.succAbove_ne _ _

theorem adjoin_step (i : Fin n) :
    (A.adjoinAt x j i.succ).σ * Equiv.swap i.castSucc i.succ =
    (A.adjoinAt x j i.castSucc).σ := by
  apply Equiv.ext
  intro l
  rcases i.succ.eq_self_or_eq_succAbove (Equiv.swap i.castSucc i.succ l) with he|⟨m,he⟩
  · have h := congrArg (Equiv.swap i.castSucc i.succ) he
    rw [Equiv.swap_apply_self,Equiv.swap_apply_right] at h
    rw [Equiv.Perm.mul_apply,he,adjoin_label,h,adjoin_label]
  · have h := congrArg (Equiv.swap i.castSucc i.succ) he
    rw [Equiv.swap_apply_self,swap_skipping] at h
    rw [Equiv.Perm.mul_apply,he,adjoin_labels,h,adjoin_labels]

end Order
end Upq.Angular
