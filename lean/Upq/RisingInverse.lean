import Upq.Lines
import Upq.TriangleInverse

/-! # Invertibility of a triangular product above its diagonal entries -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

variable (A L)

theorem down_injective {z : ℝ} (hz : ∀ k, (u k:ℝ) < z) : Function.Injective (A.down L u z) := by
  let B : Order n := ⟨fun i ↦ ⟨u i,u i,le_rfl⟩,A.σ⟩
  have h := U_injective (A := B) L (z := z) (fun i ↦ (hz i).ne')
  rw [← down_eq] at h
  exact h

theorem line_injective (i : Fin (d+1)) {z : ℝ} (hz : ∀ k, (u k:ℝ) < z) :
    Function.Injective (A.line L u i z) := by
  have hs := (L.permuteFactors (swap 0 i)).injective
  exact hs.comp ((A.down_injective (L.power d) hz).comp hs)

theorem rising_injective (d : ℕ) {z : ℝ} (hz : ∀ k, (u k:ℝ) < z) :
    Function.Injective (A.rising L u z d) := by
  cases d with
  | zero => exact Function.injective_id
  | succ d =>
    rw [rising,lines,List.ofFn_eq_map]
    generalize List.finRange (d+1) = l
    induction l with
    | nil => exact Function.injective_id
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      exact (A.line_injective L i (z := z+i.val)
        (fun k ↦ (hz k).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _)))).comp ih

end Order
end Upq.Angular
