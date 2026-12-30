import Upq.ReverseReturn
import Upq.Lemma74

/-! # Continuity of the product through singular parameters -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

private theorem cont_prod_vector {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (B : Fin d → ℝ → Module.End ℂ W)
    (h : ∀ i, Continuous fun p : ℝ × W ↦ B i p.1 p.2) (l : List (Fin d)) (x : W) (ε : ℝ) :
    Continuous fun z ↦ (l.map (fun i ↦ B i (z+ε*i.val))).prod x := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
    exact (h i).comp (f := fun z : ℝ ↦ (z+ε*i.val,
      (l.map (fun j ↦ B j (z+ε*j.val))).prod x))
      ((continuous_id.add continuous_const).prodMk ih)

theorem fused_continuous (A : Order n) (L : Space n) (d : ℕ) (x : (L.power d).V) (ε : ℝ) :
    Continuous fun z ↦ A.fused L z ε d x := by
  cases d with
  | zero => exact continuous_const
  | succ d =>
    simp only [fused,List.ofFn_eq_map]
    exact cont_prod_vector (A.position L) (A.position_continuous L) _ x ε

theorem Off.delta_ne {z : ℝ} (hz : A.Off z) : (A.delta z:ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero,delta]
  refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
  exact mul_ne_zero (sub_ne_zero.mpr (hz.1 i)) (sub_ne_zero.mpr (hz.2 i))

theorem reversed_P (A : Order n) (L : Space n) (z : ℝ) (x : L.reflected.Bundle) :
    L.backAux (A.reflected.P L.reflected z x) = A.Q L z (L.backAux x) := by
  rw [← L.back_reverse (A.Q _ _ _),← reflected_P,L.reverse_back]

end Order
end Upq.Angular
