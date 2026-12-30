import Upq.DefiningFace
import Upq.TriangleWeights
import Upq.FaceProduct
import Upq.CompactSigns

/-! # Restricting both triangular factors and their product -/

noncomputable section
namespace Upq.Angular.Order
variable {n : ℕ} {L : Space n} {M : Space (n+1)}
  (A : Order n) (x : Row) (k : Fin (n+1)) (F : L.Face M x.γ)

theorem face_below (v : L.Bundle) :
    (A.append x k).below M (F.inclusion v) = F.inclusion (A.below L v) := by
  apply M.bundle_ext
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [below_apply,Fin.sum_univ_castSucc]
    simp [F.cross]
  | cast i =>
    rw [below_apply,Fin.sum_univ_castSucc,F.component,F.component,below_apply,
      map_add,map_smul,map_sum,append_old,F.component_last,map_zero,ite_self,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [F.component,F.old,A.append_earlier x k]
    split <;> simp

theorem face_above (v : L.Bundle) :
    (A.append x k).above M (F.inclusion v) = F.inclusion (A.above L v) := by
  apply M.bundle_ext
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [above_apply,Fin.sum_univ_castSucc]
    simp [F.cross]
  | cast i =>
    rw [above_apply,Fin.sum_univ_castSucc,F.component,F.component,above_apply,
      map_add,map_smul,map_sum,append_old,F.component_last,map_zero,ite_self,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [F.component,F.old,A.append_earlier x k]
    split <;> simp

theorem face_P (z : ℝ) (v : L.Bundle) :
    (A.append x k).P M z (F.inclusion v) = F.inclusion (A.P L z v) := by
  have ht : (A.append x k).T M z (F.inclusion v) = F.inclusion (A.T L z v) := by
    simp [T,A.face_above x k F]
  rw [P,P,Module.End.mul_apply,Module.End.mul_apply,ht]
  simp [U,A.face_below x k F]

variable {A x k}
include F
theorem face_positive (h : L.Rational) (h' : M.Rational) {D : Rows}
    (ha : (A.append x k).Presents D) (hb : ∀ i, x.γ ≤ A.γ i)
    (hp : (A.append x k).Nonnegative M) : A.Nonnegative L := by
  intro v hv
  have hv' := F.weight hv
  rw [← A.append_γ x k] at hv'
  have hpos := hp _ hv'
  rw [A.face_H x k F h h' ha hb v hv,F.isometry] at hpos
  exact hpos

theorem face_poly (h : L.Rational) (h' : M.Rational) {D : Rows}
    (ha : (A.append x k).Presents D) (hb : ∀ i, x.γ ≤ A.γ i)
    {z : ℝ} (hp : (A.append x k).PolyNonnegative M z) :
    A.PolyNonnegative L z := by
  intro v hv
  have hv' := F.defining.weight hv
  rw [← A.append_γ x k] at hv'
  have hpos := hp _ hv'
  rw [show F.defining.f = F.inclusion from rfl,A.face_P x k F] at hpos
  change 0 ≤ (inner ℂ ((A.append x k).H M.defining (F.defining.f (A.P L z v))) (F.defining.f v)).re at hpos
  rw [A.face_H x k F.defining h.defining h'.defining ha hb _ (A.P_weight h z hv),F.defining.isometry] at hpos
  exact hpos

end Upq.Angular.Order
