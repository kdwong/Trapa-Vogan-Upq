import Upq.Aq.BlockRoots

/-! # A prescribed compact type forces the middle degree -/

noncomputable section
open ClassicalFPP CategoryTheory TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.UnitaryMatrixCoordinates
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  (Q : G.coords.BlockInductionCoordinates d B H)

open Finset LieCochain UnitaryBlockDatum UnitarySection
local notation "I" => stage (G := G) Q
local notation "ι" => Fin (p+q)

/-- In the extremal case all positive compact root spaces and no
negative compact root space must occur in the exterior power. -/
theorem middle {n : ℕ} (hd : d.IsValid) {X : Representations.{0} G.pair}
    {Z : Representations.{0} Q.leviPair} {U : Representations.{0} Q.parabolicPair}
    {μ : Dominant p q} (hμ : μ.val = d.lowestWeight) (ho : G.Occurs X μ)
    (hZ : Scalar Q (grading d) Z) (hU : Q.IsNormalizedInflation Z U)
    (e : X ≅ (I).induced n U) : n = d.inductionDegree := by
  let z := grading d
  have hz := increasing d
  obtain ⟨T,hT,f,hf,he⟩ := CompactRelative.cochain (G := G) (I) (U := U) e ho
  have ht := hT.ordered _ (ordered z hd hz)
  rw [highest z μ,hμ] at ht
  rw [← positive_roots d]
  refine ExteriorWeight.forced_degree (C := T.action (Rows.diag G (z ∘ d.coordinateBlock)))
    (B := quotientAdjointLieHom (I).compactLeviImage (compact Q z))
    (Matrix.stdBasis ℂ (ι) (ι)) (quotient Q) (weight z) (quotient_weight Q z)
    ((Submodule.Quotient.mk_surjective _).comp (Rows.project_onto G))
    (zero_slot Q) n f hf ht (((I).coinduction.obj U).action (parabolic Q z).val) (he (compact Q z)) ?_
  intro w v hv hn
  have h := lower Q z hd hz hZ hU w v hv hn
  rw [weight_sum z hz,add_comm] at h
  exact h

end Upq.Aq.BlockInduction
end
