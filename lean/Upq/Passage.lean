import Upq.RegularDisplacement
import Upq.TravelProjection

/-! # A first label with prescribed signed endpoints -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

namespace Order

def passage (u v : Weight n) (a c : ℤ) (i : Fin n) : ℝ :=
  (↑(a-c:ℤ):ℝ)/2 - orientationRadius u v i

theorem passage_add (u v : Weight n) (a c : ℤ) (d : ℕ) :
    passage u v a (c+d) = fun i ↦ passage u v a c i - d/2 := by
  funext i
  unfold passage
  push_cast
  ring

theorem front_pair (A : Order n) (a c : ℤ) (k : Fin (n+1)) :
    (A.prepend (pair a c) k).γ = frontWeight A.γ (a+c) := by
  rw [prepend_γ]
  have e : (pair a c).γ = a+c := by unfold pair Row.γ; dsimp; omega
  rw [e]

def labelsTo (A : Order n) (k : Fin (n+1)) :=
  ((List.finRange n).take k.val).map A.σ

def labels (A : Order n) := (List.finRange n).map A.σ

@[simp] theorem labels_zero (A : Order n) : A.labelsTo 0 = [] := by simp [labelsTo]

@[simp] theorem labels_last (A : Order n) : A.labelsTo (Fin.last n) = A.labels := by
  simp [labelsTo,labels,List.take_of_length_le]

theorem labels_next (A : Order n) (i : Fin n) :
    A.labelsTo i.succ = A.labelsTo i.castSucc ++ [A.σ i] := by
  unfold labelsTo
  rw [Fin.val_succ,List.take_succ_eq_append_getElem (by simp),
    List.map_append,List.map_singleton,List.getElem_finRange]
  rfl

theorem labels_nodup (A : Order n) : A.labels.Nodup :=
  (List.nodup_finRange n).map A.σ.injective

end Order
end Upq.Angular
