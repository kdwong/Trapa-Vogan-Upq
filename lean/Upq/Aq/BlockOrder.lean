import Upq.Aq.BlockBounds
import Upq.BlockEquality

/-! # Compact weight inequalities for the cohomologically induced block module -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : G.coords.BlockInductionCoordinates d B D)

open UnitaryBlockDatum UnitarySection LieCochain Finset
variable (z : Fin d.length → ℂ)
local notation "t" => z ∘ d.coordinateBlock
local notation "I" => stage (G := G) Q
local notation "ι" => Fin (p+q)

/-- The compact exterior contribution cancels from the two weight bounds. -/
theorem bound (hd : d.IsValid) (hz : Monotone fun i ↦ (z i).re)
    {X : Representations.{0} G.pair} {μ : Dominant p q}
    (h : Q.Selects X) (ho : G.Occurs X μ) :
    (value z d.lowestWeight).re ≤ (value z μ.val).re := by
  obtain ⟨Z,U,T,hZ,hU,hT,f,hf,he⟩ := selected_cochain Q h ho
  have ht := hT.ordered _ (ordered z hd hz)
  rw [highest z μ] at ht
  have hb := ExteriorWeight.tensor (C := ((I).coinduction.obj U).action (parabolic Q z).val)
    (exterior Q z hz d.inductionDegree) ht f hf (he (compact Q z))
    _ (lower Q z hd hz (scalar Q z hZ) hU)
  exact le_of_add_le_add_left hb

private def indicator {n : ℕ} (k : ℕ) (i : Fin n) : ℂ := if k < i.val then 1 else 0

theorem partial_value (d : UnitaryBlockDatum p q) (k : ℕ) (μ : UnitaryWeight p q) :
    (value (d := d) (indicator k) μ).re = sumOn μ (above (Blocks.label d) k) := by
  rw [value,← Equiv.sum_comp (finSumFinEquiv (m := p) (n := q)),Complex.re_sum,sumOn,above,sum_filter]
  simp [indicator,coordinateBlock,UnitaryWeight.matrixEntry,Upq.entry,Blocks.label,apply_ite Complex.re]

theorem dominates (hd : d.IsValid) {X : Representations.{0} G.pair} {μ : Dominant p q}
    (h : G.coords.InInducedSeries d X) (ho : G.Occurs X μ) :
    Upq.Blocks.Dominates d μ.val := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := h
  intro k
  rw [← partial_value,← partial_value]
  apply bound Q _ hd _ hQ ho
  intro i j hij
  simp only [indicator]
  split_ifs <;> first | omega | simp

end Upq.Aq.BlockInduction
