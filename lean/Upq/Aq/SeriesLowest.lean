import Upq.Aq.ThetaCost
import Upq.Aq.ChangeChamber

/-! # Lowest compact types of cohomologically induced principal series -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
open BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q n : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {X Y : Representations.{0} G.pair} {ν μ : Dominant p q}

namespace BlockInduction
variable {d : UnitaryBlockDatum p q} (Q : G.coords.BlockInductionCoordinates d B H)
local notation "I" => stage (G := G) Q

/-- A necessary inequality for a compact type in any degree, tested
on any real ordered diagonal in the center of the Levi. -/
theorem necessary (hd : d.IsValid) {Z : Representations.{0} Q.leviPair}
    {U : Representations.{0} Q.parabolicPair} (z : Fin d.length → ℂ)
    (hz : Monotone fun k ↦ (z k).re) (hZ : Scalar Q z Z)
    (hU : Q.IsNormalizedInflation Z U) (e : X ≅ (I).induced n U)
    (ho : G.Occurs X ν) :
    (value (d := d) z d.lowestWeight).re ≤ (value (d := d) z ν.val).re := by
  obtain ⟨T,hT,f,hf,he⟩ := CompactRelative.cochain (G := G) (I) (U := U) e ho
  have ht := hT.ordered _ (ordered z hd hz)
  rw [highest z ν] at ht
  have h := ExteriorWeight.tensor (exterior Q z hz n) ht f hf (he (compact Q z))
    _ (lower Q z hd hz hZ hU)
  exact le_of_add_le_add_left h

end BlockInduction

open Vogan
variable {D : Data p q} {c : Chamber}

/-- Every compact type of a subquotient, in either chamber and
in any degree, has shifted norm at least that of the fine type
translated by twice the noncompact half-sum. -/
theorem Vogan.Data.Standard.series_cost (h : D.Standard) (hy : D.Series G c n Y)
    (hs : X.IsSubquotient Y) (ho : G.Occurs X ν) : D.weight.cost ≤ ν.val.cost := by
  obtain ⟨B,H,hB,hH,u,v,Q,hY⟩ := hy
  obtain ⟨Z,hz,U,i,f,hi,hf⟩ := (Vogan.Data.constituent_iff Q).mp ⟨Y,hY,hs⟩
  have ht := occurrence (morphism_intertwines i) (morphism_intertwines f) hi hf ho
  exact h.cost_le ν (BlockInduction.necessary (G := G) (d := D.datum)
    (D.place false true Q) (n := n) h.valid D.diagonal h.diagonal_mono
    (Vogan.Data.Principal.scalar Q hz _) (inflation Q Z) (Iso.refl _) ht)

theorem Vogan.Data.Standard.lowest (h : D.Standard) (hy : D.Series G c n Y)
    (hs : X.IsSubquotient Y) (hw : μ.val = D.weight) (ho : G.Occurs X μ) :
    G.Lowest X μ :=
  ⟨ho,fun _ hv ↦ hw.symm ▸ h.series_cost hy hs hv⟩

end Upq.Aq
end
