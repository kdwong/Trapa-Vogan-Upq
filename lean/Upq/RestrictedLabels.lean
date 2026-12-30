import Upq.CofactorStep
import Upq.Passage
import Upq.MiddleRoute

/-! # Restricting the ordered list of radial labels -/

noncomputable section
namespace Upq.Angular.Order
variable {n a : ℕ} {A : Order n} {B : Order a} {f : Fin a → Fin n}

def within (f : Fin a → Fin n) (i : Fin n) : Bool := decide (∃ j, f j = i)
theorem within_true (f : Fin a → Fin n) (i) : within f (f i) = true :=
  decide_eq_true ⟨i,rfl⟩

structure Suborder (B : Order a) (A : Order n) (f : Fin a → Fin n) : Prop where
  inj : Function.Injective f
  earlier : ∀ i j, B.earlier i j ↔ A.earlier (f i) (f j)
  radius : ∀ i, B.ν i = A.ν (f i)

theorem Suborder.labels (h : B.Suborder A f) : A.labels.filter (within f) = B.labels.map f := by
  let : Std.Antisymm A.earlier := ⟨fun i j hij hji ↦ False.elim (lt_asymm hij hji)⟩
  apply List.Perm.eq_of_pairwise' (A.labels_sorted.filter _)
    (List.pairwise_map.mpr (B.labels_sorted.imp (fun {_ _} e ↦ (h.earlier _ _).mp e)))
  apply (List.perm_ext_iff_of_nodup (A.labels_nodup.filter _) (B.labels_nodup.map h.inj)).mpr
  intro i
  simp only [List.mem_filter,List.mem_map,within,decide_eq_true_eq,A.labels_all,B.labels_all,
    true_and]

def laterLabels (A : Order n) (i) := A.labels.filter (fun j ↦ decide (A.earlier i j))

theorem laterLabels_at (A : Order n) (i) : A.laterLabels (A.σ i) = (after i).map A.σ := by
  unfold laterLabels labels
  rw [List.filter_map]
  simp only [Function.comp_def,earlier,Equiv.symm_apply_apply,after]

theorem Suborder.laterLabels (h : B.Suborder A f) (i) :
    (A.laterLabels (f i)).filter (within f) = (B.laterLabels i).map f := by
  have e (p q : Fin n → Bool) (l : List (Fin n)) :
      (l.filter p).filter q = (l.filter q).filter p := by
    simp only [List.filter_filter,Bool.and_comm]
  unfold Order.laterLabels
  rw [e,h.labels,List.filter_map]
  simp only [Function.comp_def,h.earlier]

def outwardAt (A : Order n) (i j : Fin n) : Crossing n := ⟨i,j,A.ν i - A.ν j⟩
def inwardAt (A : Order n) (i j : Fin n) : Crossing n := ⟨i,j,A.ν i + A.ν j⟩
def sweepAt (A : Order n) (i : Fin n) :=
  (A.laterLabels i).map (A.outwardAt i) ++ (A.laterLabels i).reverse.map (A.inwardAt i)

theorem radial_word (A : Order n) : A.word = A.labels.flatMap A.sweepAt := by
  rw [word,labels,List.flatMap_map]
  congr 1
  funext i
  rw [sweepAt,laterLabels_at,List.map_map,← List.map_reverse,List.map_map]
  rfl

end Upq.Angular.Order
