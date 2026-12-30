import AlgebraicFPP.UnitaryCompactUnits
import Upq.Compact
import Upq.Aq.CoordinatesMap

/-! # The compact tangent space and the compact cases -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour Matrix WithConv
open scoped TensorProduct
namespace Upq

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ}

namespace Aq
namespace Rows
theorem row_eq (i : Fin (p+q)) : UnitarySection.row p q i = decide (¬ i.val < p) := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [UnitarySection.row]

theorem compact_iff (G : UnitaryPair p q) (x : G.g) :
    x ∈ LinearMap.range G.pair.inclusion.toLinearMap ↔
      splits (p := p) (q := q) (G.coords.lie x) := by
  have h : (∃ D, G.coords.lie (G.pair.inclusion D) = G.coords.lie x) ↔
      ∀ i j, UnitarySection.row p q i ≠ UnitarySection.row p q j → G.coords.lie x i j = 0 :=
    G.coords.compactMatrixMap_range _
  have hinj (a : G.g) : G.coords.lie a = G.coords.lie x ↔ a = x := G.coords.lie.injective.eq_iff
  simpa only [hinj,row_eq,ne_eq,decide_eq_decide,not_iff_not] using! h

end Rows

end Aq

namespace UnitaryPair
open Aq.Rows
variable (G : UnitaryPair p q)

/-- Every complex block diagonal matrix belongs to the compact Lie algebra. -/
theorem block_in_image (X : Matrix (Fin p) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ) :
    ∃ Z, G.coords.lie (G.pair.inclusion Z) = unitaryBlockDiagonal X Y :=
  UnitaryMatrixCoordinates.BlockInductionCoordinates.compact_tangent G.coords X Y

theorem compact_inclusion_surjective (h : p = 0 ∨ q = 0) :
    Function.Surjective G.pair.inclusion := by
  intro A
  apply (compact_iff G A).mpr
  intro i j hij
  exfalso
  apply hij
  omega

/-- Theorem 1.1 in all compact ranks, including rank zero. -/
theorem theorem11_compact (h : p = 0 ∨ q = 0) : G.Theorem11 := by
  intro V hc hi _ H τ ht _ hn
  exact ⟨G.firstTests_of_unitary V hc hi H τ ht.1 hn,
    fun _ ↦ G.unitary_of_surjective V hi (G.compact_inclusion_surjective h) H τ ht.1 hn⟩

end UnitaryPair
end Upq
