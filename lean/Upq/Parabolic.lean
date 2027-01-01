import Upq.Aq.BlockOrder
import Upq.Aq.ThetaClassification
import Upq.SegmentChoice

/-! # Initial unions of blocks for a specified lowest compact type -/

noncomputable section
open ClassicalFPP
namespace Upq.Datum
open Blocks

/-- Every compact type of the designated constituent satisfies the partial
sum inequalities for its inducing blocks. -/
theorem block_support (D : Datum) :
    ∃ (d : UnitaryBlockDatum D.p D.q) (hd : d.IsValid),
      D.G.Occurs D.X (base d hd) ∧ ∀ μ : D.Weight, D.G.Occurs D.X μ → Dominates d μ.val := by
  obtain ⟨Λ,hΛ,_⟩ := D.integral
  obtain ⟨d,hd,hμ,_,h⟩ := Aq.External.classification D.hc D.irr ⟨Λ,hΛ⟩
  exact ⟨d,hd,hμ.1,fun _ hν ↦ Aq.BlockInduction.dominates hd h hν⟩

/-- Lemma 2.2 for the specified lowest type, including singular characters. -/
theorem block_inequalities (D : Datum) :
    ∃ (d : UnitaryBlockDatum D.p D.q), d.IsValid ∧ Equality d D.τ.val ∧
      ∀ k : ℕ, D.Cut (above (label d) k) := by
  obtain ⟨d,hd,ho,h⟩ := D.block_support
  exact ⟨d,hd,transfer_to_specified D d hd ho h⟩

/-- The partial sum cut with comparison (6) at the first drop. -/
theorem segment_choice : SegmentChoice := by
  intro D
  obtain ⟨d, hd, he, hc⟩ := D.block_inequalities
  exact segment_of_equality D d hd he hc

theorem reduce_of_lift (lift : LiftNegative) (D : Datum) (μ : D.Weight) (bad : D.Bad μ) :
    Reduced := reduction_from_lifts segment_choice lift D μ bad

end Upq.Datum
