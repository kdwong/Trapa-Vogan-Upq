import Upq.TensorColumn

/-! # Preservation of compact multiplicity spaces by (31) -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} {L : Space n} {S : L.Bundle →ₗ[ℂ] V}

theorem LowerMap.of_columns (he : Column.Equivariant (Axes.D E) L.E (L.columns S))
    (hf : ∀ i v, FixedUpper E (L.columns S i v)) : LowerMap L.defining E S := by
  refine LowerMap.mk ?_ ?_
  · intro a b x
    change E (.inl a) (.inl b) (S x) = 0
    rw [← L.decompose x,map_sum,map_sum]
    exact sum_eq_zero (fun i _ ↦ hf i _ a b)
  · intro a b x
    change Axes.D E a b (S x) = S (L.defining.E a b x)
    rw [← L.decompose x,map_sum,map_sum,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [L.insert_action,map_add]
    have hi := he a b i (L.component i x)
    simp only [Space.columns,comp_apply] at hi
    rw [hi]
    split <;> simp

namespace Angular.Space

def auxiliary (L : Space n) (E : Compact.Action p n V) (z : ℝ)
    (S : L.Bundle →ₗ[ℂ] V) : L.Bundle →ₗ[ℂ] V :=
  L.combine (Column.act (quad E (offset p n - z)) 0 (L.columns S))

theorem auxiliary_columns (z : ℝ) :
    L.columns (L.auxiliary E z S) = Column.act (quad E (offset p n - z)) 0 (L.columns S) := by
  funext i
  apply LinearMap.ext
  intro v
  exact L.combine_insert _ i v

theorem auxiliary_apply (z : ℝ) (i : Fin n) (v : L.V) :
    L.auxiliary E z S (L.insertAt i v) = ∑ j, quad E (offset p n - z) i j (S (L.insertAt j v)) := by
  rw [auxiliary,combine_insert,Column.act_apply,zero_smul,zero_add]
  rfl

end Angular.Space

theorem LowerMap.auxiliary (hS : LowerMap L.defining E S) (h : TensorPair.MatrixUnits E)
    (z : ℝ) : LowerMap L.defining E (L.auxiliary E z S) := by
  apply LowerMap.of_columns
  · rw [Space.auxiliary_columns]
    exact Column.transform (quad_covariant h _) hS.columns _
  · intro i v a b
    rw [Space.auxiliary_columns,Column.act_apply,zero_smul,zero_add,map_sum]
    apply sum_eq_zero
    intro j _
    rw [commutator_eq (quad_upper h _ _ _ _ _),hS.columns_fixed j v,map_zero,LinearMap.zero_apply,add_zero]

end Upq
