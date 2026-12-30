import Upq.FirstSweep
import Upq.DoublePassage

/-! # Identification of the first sweep with the two passages -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable (A) (x : Row)

def crossFirst (t : Fin n → ℝ) (i : Fin n) : Crossing (n+1) := ⟨0,i.succ,t i⟩

theorem labels_reverse : A.reverse.labels = A.labels.reverse := by
  rw [labels,labels,← List.map_reverse,List.finRange_reverse,List.map_map]
  rfl

theorem first_sweep :
    (A.prepend x 0).sweep 0 =
    A.labels.map (crossFirst (passage A.upperEnd A.lowerEnd x.u x.v)) ++
    A.reverse.labels.map (crossFirst (passage A.lowerEnd A.upperEnd x.u x.v)) := by
  rw [sweep,after_first,labels_reverse,labels,← List.map_reverse,← List.map_reverse,
    List.map_map,List.map_map,List.map_map,List.map_map]
  congr 2
  · funext i
    simp only [Function.comp_apply,outward,prepend_new_label,prepend_label_succ,ν,
      prepend_zero,prepend_old]
    rfl
  · funext i
    simp only [Function.comp_apply,inward,prepend_new_label,prepend_label_succ,ν,
      prepend_zero,prepend_old,crossFirst,passage,orientationRadius,upperEnd,lowerEnd,
      Row.radius,Row.diameter]
    congr 1
    push_cast
    ring

theorem operator_travel (M : Space (n+1)) (t : Fin n → ℝ) (l : List (Fin n)) :
    (A.prepend x 0).operator M (l.map (crossFirst t)) = M.travel A.γ x.γ t l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,operator,travel,prepend_γ,ih]
    rfl

theorem first_operator (M : Space (n+1)) :
    (A.prepend x 0).operator M ((A.prepend x 0).sweep 0) = A.excursion M x.u x.v := by
  rw [first_sweep,operator_append,operator_travel,operator_travel]
  rfl

end Order
end Upq.Angular
