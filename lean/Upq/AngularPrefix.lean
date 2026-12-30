import Upq.TriangularScalars
import Upq.RatioLimit

/-! # Complete initial angular blocks and dominant one-box subtractions -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}

def BlockEnd (γ : Weight n) (j : Fin n) := ∀ k, j < k → γ k < γ j

theorem block_end_iff (ha : Antitone γ) :
    BlockEnd γ j ↔ Antitone (γ - box j) := by
  constructor
  · intro h k l hkl
    rcases hkl.eq_or_lt with rfl|hkl
    · exact le_rfl
    have he := ha hkl.le
    simp only [Pi.sub_apply,box]
    by_cases hk : k = j
    · subst k
      have := h l hkl
      simp [hkl.ne']
      omega
    split_ifs <;> omega
  · intro h k hjk
    have he := h hjk.le
    rw [Pi.sub_apply,Pi.sub_apply,box,box,if_neg hjk.ne',if_pos rfl] at he
    omega

theorem next_end (ha : Antitone γ) (h : i.val + 1 = j.val) (hne : γ i ≠ γ j) :
    BlockEnd γ i := by
  intro k hk
  exact lt_of_le_of_lt (ha (show j ≤ k by omega)) (lt_of_le_of_ne
    (ha (show i ≤ j by omega)) hne.symm)

namespace Order

def selected (A : Order n) (S : Finset (Fin n)) : Rows := S.val.map A.row

def initial (A : Order n) (j : Fin n) : Rows := A.selected (Iic j)

theorem selected_mem (A : Order n) (S : Finset (Fin n)) (x : Row) :
    x ∈ A.selected S ↔ ∃ i ∈ S, A.row i = x := Multiset.mem_map

theorem initial_cons (A : Order n) (i : Fin n) :
    A.initial i = A.row i ::ₘ A.selected (Iio i) := by
  unfold initial selected
  rw [Iic_eq_cons_Iio]
  exact Multiset.map_cons _ _ _

theorem initial_step (A : Order (n+1)) (i : Fin n) :
    A.initial i.succ = A.row i.succ ::ₘ A.initial i.castSucc := by
  rw [initial_cons,smaller_successor]
  rfl

theorem split_initial (ha : A.Presents D) (hj : BlockEnd A.γ j) :
    ∃ R, D = A.initial j + R ∧ Cut (A.initial j) R := by
  refine ⟨A.selected (Ioi j),?_,?_⟩
  · have he : (Iic j).val + (Ioi j).val = univ.val := by
      have hd : Disjoint (Iic j) (Ioi j) := disjoint_left.mpr fun _ hi hk ↦
        (mem_Ioi.mp hk).not_ge (mem_Iic.mp hi)
      rw [← Finset.disjUnion_val _ _ hd]
      apply congrArg Finset.val
      ext i
      simp only [mem_disjUnion,mem_Iic,mem_Ioi,mem_univ,iff_true]
      exact le_or_gt _ _
    rw [← ha.1,rows,← he,Multiset.map_add]
    rfl
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := (A.selected_mem _ _).mp hx
    obtain ⟨k,hk,rfl⟩ := (A.selected_mem _ _).mp hy
    exact (hj k (mem_Ioi.mp hk)).trans_le (ha.2.1 (mem_Iic.mp hi))

end Order
end Upq.Angular
