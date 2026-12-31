import Upq.Aq.Arrays
import Upq.Aq.RootCount
import Upq.Aq.CoinducedAction

/-! # Compact permutations matching ordered parabolics of equal block sizes -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf
open Rows
variable {p q : ℕ} {I J : Columns} {G : UnitaryPair p q}

private theorem enum_fibres {m n : ℕ} (f : Fin m → Fin n) :
    enum (fun i ↦ ((f i).val : ℤ)) =
      ∑ k : Fin n, Multiset.replicate (univ.filter fun i ↦ f i = k).card (k.val:ℤ) := by
  have hs : enum (fun i ↦ ((f i).val : ℤ)) = ∑ i, ({((f i).val : ℤ)} : Multiset ℤ) := by
    rw [← Multiset.sum_map_singleton (enum _),enum,Multiset.map_map]
    rfl
  rw [hs,← sum_fiberwise' univ f (fun i ↦ ({(i.val:ℤ)} : Multiset ℤ))]
  apply sum_congr rfl
  intro k _
  rw [sum_const]
  generalize (univ.filter fun i ↦ f i = k).card = t
  induction t with
  | zero => simp
  | succ t ih => rw [succ_nsmul',ih,Multiset.replicate_succ,Multiset.singleton_add]

private theorem sizes (I : Columns) (a : ℤ) :
    opens a I = ∑ k : Fin I.length, Multiset.replicate I[k].r (a + k.val) ∧
    closes a I = ∑ k : Fin I.length, Multiset.replicate I[k].s (a + k.val) := by
  induction I generalizing a with
  | nil => simp
  | cons t I ih =>
    rw [opens_cons,closes_cons,(ih (a+1)).1,(ih (a+1)).2]
    simp only [List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.cast_zero,
      Nat.cast_succ,add_zero,
      show ∀ k : ℕ, a + ((k:ℤ) + 1) = a+1+k from by intros; omega]
    exact ⟨rfl,rfl⟩

private theorem rows (d : Layout I p q) :
    enum (fun i ↦ ((d.top i).val:ℤ)) = opens 0 I ∧
    enum (fun j ↦ ((d.bot j).val:ℤ)) = closes 0 I := by
  simp only [enum_fibres,d.top_count,d.bot_count,(sizes I 0).1,(sizes I 0).2,zero_add,and_self]

structure Matching (P : Parabolic G I) (Q : Parabolic G J) where
  top : Perm (Fin p)
  bot : Perm (Fin q)
  block : ∀ i, (P.layout.block i).val = (Q.layout.block (reorder top bot i)).val

namespace Matching
variable {P : Parabolic G I} {Q : Parabolic G J}

theorem exists_of_counts (P : Parabolic G I) (Q : Parabolic G J)
    (hu : opens 0 I = opens 0 J) (hd : closes 0 I = closes 0 J) : Nonempty (Matching P Q) := by
  obtain ⟨s,hs⟩ := enum_equiv ((rows Q.layout).1.trans (hu.symm.trans (rows P.layout).1.symm))
  obtain ⟨t,ht⟩ := enum_equiv ((rows Q.layout).2.trans (hd.symm.trans (rows P.layout).2.symm))
  refine ⟨s,t,fun i ↦ ?_⟩
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := p) (n := q)).surjective i
  cases i with
  | inl i =>
    simp only [Layout.block,reorder,trans_apply,symm_apply_apply,sumCongr_apply,
      Sum.map_inl,Sum.elim_inl]
    exact Nat.cast_injective (R := ℤ) (congrFun hs i)
  | inr i =>
    simp only [Layout.block,reorder,trans_apply,symm_apply_apply,sumCongr_apply,
      Sum.map_inr,Sum.elim_inr]
    exact Nat.cast_injective (R := ℤ) (congrFun ht i)

variable (d : Matching P Q)
abbrev π := Rows.reorder d.top d.bot

def symm : Matching Q P where
  top := d.top⁻¹
  bot := d.bot⁻¹
  block i := by
    change _ = (P.layout.block (d.π.symm i)).val
    rw [d.block,show Rows.reorder d.top d.bot = d.π from rfl,apply_symm_apply]

theorem side (i) : (d.π i).val < p ↔ i.val < p := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := p) (n := q)).surjective i
  cases i <;> simp [π,reorder]

theorem equal (i j) : P.layout.block i = P.layout.block j ↔
    Q.layout.block (d.π i) = Q.layout.block (d.π j) := by
  rw [Fin.ext_iff,d.block,d.block]
  exact Fin.ext_iff.symm

theorem lt (i j) : P.layout.block i < P.layout.block j ↔
    Q.layout.block (d.π i) < Q.layout.block (d.π j) := by
  rw [Fin.lt_def,d.block,d.block]
  rfl

include d in
theorem degree : P.N.degree = Q.N.degree := by
  rw [P.degree_card,Q.degree_card]
  refine Fintype.card_congr ((d.π.prodCongr d.π).subtypeEquiv ?_)
  intro ij
  exact and_congr (iff_congr (d.side _).symm (d.side _).symm) (d.lt _ _)

end Matching
end Upq.Aq.Pf
end
