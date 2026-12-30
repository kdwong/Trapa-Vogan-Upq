import Upq.MarkedTravel
import Upq.OrientedOpposition

/-! # The regular approach to the first position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}
variable {x : Row} {k : Fin (n+1)}

def approach (A : Order n) (x : Row) (k : Fin (n+1)) (M : Space (n+1)) :=
  M.travel A.γ x.γ (-passage A.upperEnd A.lowerEnd x.u x.v) (A.labelsTo k).reverse

theorem approach_weight (hm : M.Rational) {y : M.V}
    (hy : y ∈ M.weight (A.prepend x k).γ) :
    A.approach x k M y ∈ M.weight (frontWeight A.γ x.γ) := by
  rw [prepend_γ] at hy
  exact travel_weight hm _ _ hy

theorem approach_polynomial (hh : ∀ i, A.γ i ≤ x.γ) (ha : (A.prepend x k).Presents D)
    (hm : M.Rational) {y : M.Bundle} (hy : y ∈ M.defining.weight (A.prepend x k).γ) (z : ℝ) :
    A.approach x k M.defining ((A.prepend x k).P M z y) =
      (A.prepend x 0).P M z (A.approach x k M.defining y) := by
  rw [prepend_γ] at hy
  rw [← marked_P,← marked_P]
  exact marked_before (presents_split hh ha).sum rfl hm hy hh (presents_split hh ha).prior z

theorem tail_opposition_weight (A : Order n) (hm : M.Rational) {y : M.V}
    (hy : y ∈ M.weight (frontWeight A.γ b)) :
    A.H M.tailSpace y ∈ M.weight (frontWeight A.γ b) := by
  have ho : y ∈ M.tailSpace.weight A.γ := by
    intro i
    have h := hy i.succ
    rw [front_old] at h
    exact h
  intro i
  induction i using Fin.cases with
  | zero =>
    have he := opposition_map hm.tailSpace hm.tailSpace (M.E 0 0) (by
      intro i j v
      exact sub_eq_zero.mp (by
        simpa only [if_neg (Fin.succ_ne_zero j),if_neg (Fin.succ_ne_zero i),sub_zero]
          using hm.bracket i.succ j.succ 0 0 v)) A y
    rw [← he,hy,map_smul]
  | succ i =>
    rw [front_old]
    exact A.H_weight hm.tailSpace ho i

theorem negative_passage (u v : Weight n) (a c : ℤ) :
    -passage v u c a = passage u v a c := by
  funext i
  simp only [Pi.neg_apply,passage,orientationRadius]
  push_cast
  ring

theorem positive_passage (A : Order n) (x : Row) (i : Fin n) :
    0 ≤ passage A.lowerEnd A.upperEnd x.u x.v i := by
  have hv : (A.lowerEnd i:ℝ) ≤ A.upperEnd i := by exact_mod_cast (A.row i).valid
  have hx : (x.v:ℝ) ≤ x.u := by exact_mod_cast x.valid
  rw [passage,orientationRadius]
  push_cast
  linarith

end Order
end Upq.Angular
