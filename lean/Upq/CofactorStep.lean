import Upq.SweepExcursion
import Upq.SplitVariable

/-! # One step of triangular elimination with denominators cleared -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L u) (t : ℝ)

/-- Eliminate the coordinate i and multiply the other coordinates by t − uᵢ. -/
def eliminate (i : Fin n) : Module.End ℂ L.Bundle :=
  ((t:ℂ) - u i) • 1 + L.insertAt i ∘ₗ (L.component i - L.component i ∘ₗ A.down L u t)

theorem eliminate_other (h : j ≠ i) (x : L.Bundle) :
    L.component j (A.eliminate L u t i x) = ((t:ℂ) - u i) • L.component j x := by
  simp [eliminate,L.insert_apply,h.symm]

theorem eliminate_self (i : Fin n) (x : L.Bundle) :
    L.component i (A.eliminate L u t i x) = L.component i x +
      ∑ j, if A.earlier j i then L.E j i (L.component j x) else 0 := by
  simp only [eliminate,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,comp_apply,
    map_add,map_smul,L.insert_apply,if_true,LinearMap.sub_apply,A.down_apply]
  abel

def eliminateList : List (Fin n) → Module.End ℂ L.Bundle
  | [] => 1
  | i :: l => eliminateList l * A.eliminate L u t i

theorem labels_sorted : A.labels.Pairwise A.earlier := by
  rw [labels,List.pairwise_map]
  simpa only [earlier,Equiv.symm_apply_apply] using List.pairwise_lt_finRange n

theorem labels_all (i : Fin n) : i ∈ A.labels := by
  rw [labels]
  exact List.mem_map.mpr ⟨_,List.mem_finRange (A.σ.symm i),A.σ.apply_symm_apply i⟩

theorem labels_product {R : Type} [CommMonoid R] (f : Fin n → R) :
    (A.labels.map f).prod = ∏ i, f i := by
  rw [labels,List.map_map,← List.prod_toFinset _ (List.nodup_finRange n)]
  have he : (List.finRange n).toFinset = univ := by ext; simp
  rw [he]
  exact Equiv.prod_comp A.σ f
end Order
end Upq.Angular
