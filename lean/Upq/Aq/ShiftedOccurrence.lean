import Upq.Aq.ExtremalType
import Upq.Aq.SortedHighest
import Upq.Aq.ShiftedHighest

/-! # Occurrence of the shifted Levi type in the middle degree -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Blocks.Factors
open Rows
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {I : Columns} {G : UnitaryPair p q} {P : Parabolic G I}
  {Z : Representations.{0} P.pair} {F : Factors P} {μ : Dominant p q} {ξ : F.Types}

theorem OrderedShift.normalized (o : F.OrderedShift ξ μ) {v : Z.V}
    (hv : ∀ i, v ∈ Compact.highest (F.units Z i) (ξ i))
    (x : P.compactLevi) (hx : P.triangular o.order x) :
    P.normalized Z (P.inLevi x) v = (P.compactTrace (G.coords.lie x.val.val).diag +
      highestWeight μ ((G.coords.lie x.val.val).diag ∘ o.order)) • v := by
  rw [P.normalized_apply,o.highest hv x hx,← add_smul,← P.compact_plus_noncompact,
    ← permuted_weight]
  simp only [OrderedShift.label,sub_mul,sum_sub_distrib,Matrix.diag_apply]
  congr 1
  ring

/-- Let the inducing module be irreducible. If shifting a highest weight
of its compact Levi subgroup by twice the noncompact half-sum gives
a dominant ambient weight, that compact type occurs in the middle
degree of cohomological induction. -/
theorem Shifted.occurs (h : F.Shifted ξ μ) (hi : Z.IsIrreducible) (ho : F.Occurs Z ξ) :
    G.Occurs (P.induce.obj Z) μ := by
  obtain ⟨o⟩ := h.order
  obtain ⟨v,hv,hZ⟩ := ho
  obtain ⟨u,hu,hT⟩ := reordered_highest μ P o.σ o.τ
  let χ (x : P.compactLevi) := highestWeight μ ((G.coords.lie x.val.val).diag ∘ o.order)
  let T : Representations.{0} (Rows.pair G) := (G.rep μ).tangentObject G.pair
  let : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ (Fin (G.rep μ).dim → ℂ))
  apply Parabolic.occurrence
  refine P.extremal hi (T := T) (H := P.regular o.order) (R := P.triangular o.order)
    (P.triangular_diagonal o.order _) (P.triangular_spans o.order)
    (P.triangular_diagonal o.order _) χ hu hv ?_ hT (o.normalized hZ)
  have he : χ (P.central Parabolic.slope) =
      highestWeight μ (P.weights Parabolic.slope ∘ o.order) := by
    unfold χ
    change highestWeight μ ((G.coords.lie (diag G _).val).diag ∘ o.order) = _
    rw [diag_matrix,Matrix.diag_diagonal]
  rw [he]
  exact (tangent_realizes G (G.rep μ)).reorder_bound o.σ o.τ _ o.ordered

end Upq.Aq.Blocks.Factors
end
