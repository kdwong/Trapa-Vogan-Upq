import Upq.TravelProjection
import Upq.PureTensor

/-! # Compression to the tensor with all indices equal to zero -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {t : Fin n → ℝ} {w : List (Fin n)}

theorem AdmissibleTravel.add (h : AdmissibleTravel η b t) (d : ℕ) :
    AdmissibleTravel η (b+d) (fun i ↦ t i - d/2) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.cast_succ,← add_assoc]
    have e : (fun i ↦ t i - (↑(d+1:ℕ):ℝ)/2) =
        fun i ↦ t i - d/2 - 1/2 := by funext i; push_cast; ring
    rw [e]
    exact ih.next

namespace Space

theorem zeros_weight (d : ℕ) {x : M.V} (hx : x ∈ M.weight (frontWeight η b)) :
    M.elementary (0 : Indices d (n+1)) x ∈ (M.power d).weight (frontWeight η (b+d)) := by
  induction d with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact hx
  | succ d ih =>
    rw [Nat.cast_succ,← add_assoc,front_step]
    apply ((M.power d).defining_weight _ _).mpr
    intro i
    change (M.power d).component i ((M.power d).insertAt 0 (M.elementary (0 : Indices d (n+1)) x)) ∈ _
    rw [insert_apply]
    split
    · subst i
      simpa using ih
    · exact Submodule.zero_mem _

theorem travel_zeros (hm : M.Rational) (ht : AdmissibleTravel η b t)
    (hw : w.Nodup) {x : M.V} (hx : x ∈ M.weight (frontWeight η b)) (d : ℕ) :
    M.entry (0 : Indices d (n+1))
      ((M.power d).travel η (b+d) (fun i ↦ t i - d/2) w (M.elementary 0 x)) =
      M.travel η b t w x := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero,add_zero,zero_div,sub_zero]
    rfl
  | succ d ih =>
    have hv := zeros_weight (d+1) hx
    rw [Nat.cast_succ,← add_assoc] at hv
    have he := travel_projection (hm.power d) (ht.add d) hw hv
      (fun i _ ↦ by
        change (M.power d).component i.succ ((M.power d).insertAt 0 _) = _
        rw [insert_apply,if_neg (Fin.succ_ne_zero i).symm])
    rw [elementary_next,insert_apply,Pi.zero_apply,if_pos rfl] at he
    have e : (fun i ↦ t i - (↑(d+1:ℕ):ℝ)/2) =
        fun i ↦ t i - d/2 - 1/2 := by funext i; push_cast; ring
    rw [entry_next,Nat.cast_succ,← add_assoc,e]
    exact (congrArg (M.entry (0 : Indices d (n+1))) he).trans ih

end Space
end Upq.Angular
