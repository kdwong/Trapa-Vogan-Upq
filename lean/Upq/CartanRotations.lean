import Upq.CartanPolar
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Group.Prod

/-! # Normalized Haar measure on the compact subgroup -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

open MeasureTheory TopologicalSpace
open scoped Matrix.Norms.L2Operator

def rotations (p q : ℕ) : Subgroup (RealGroup p q) where
  carrier := {u | star (matrix u) * matrix u = 1}
  one_mem' := by change star (1 : UnitaryMatrixLie p q) * 1 = 1; simp
  mul_mem' := by
    intro u v hu hv
    change star (matrix u * matrix v) * (matrix u * matrix v) = 1
    rw [star_mul,Matrix.mul_assoc,← Matrix.mul_assoc (star (matrix u)),show star (matrix u) * matrix u = 1 from hu,
      Matrix.one_mul]
    exact hv
  inv_mem' := by
    intro u hu
    have he : star (matrix u) = matrix u⁻¹ :=
      left_inv_eq_right_inv (show star (matrix u) * matrix u = 1 from hu) u.val.val_inv
    change star (matrix u⁻¹) * matrix u⁻¹ = 1
    rw [← he,star_star]
    exact mul_eq_one_comm.mp hu

instance rotations_countable (p q : ℕ) : SecondCountableTopology ↥(rotations p q) :=
  Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology

private def compactSet (p q : ℕ) : Set (UnitaryMatrixLie p q) :=
  {x | star x * unitarySignatureMatrix p q * x = unitarySignatureMatrix p q ∧ star x * x = 1}

private theorem compact_rotations (p q : ℕ) : IsCompact (compactSet p q) := by
  apply (isCompact_closedBall (0 : UnitaryMatrixLie p q) (‖(1 : UnitaryMatrixLie p q)‖ + 1)).of_isClosed_subset
  · exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have he := CStarRing.norm_star_mul_self (x := x)
  rw [hx.2] at he
  nlinarith [sq_nonneg (‖x‖-1)]

instance rotations_compact (p q : ℕ) : CompactSpace ↥(rotations p q) := by
  let f (x : compactSet p q) : ↥(rotations p q) :=
    ⟨⟨⟨x.val,star x.val,mul_eq_one_comm.mp x.property.2,x.property.2⟩,x.property.1⟩,x.property.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Units.continuous_iff.mpr
    exact ⟨continuous_subtype_val,continuous_subtype_val.star⟩
  have ho : Function.Surjective f := fun u ↦
    ⟨⟨matrix u.val,u.val.property,u.property⟩,Subtype.ext (Subtype.ext (Units.ext rfl))⟩
  let _ := isCompact_iff_compactSpace.mp (compact_rotations p q)
  exact ⟨ho.range_eq ▸ isCompact_range hf⟩

def whole (p q : ℕ) : PositiveCompacts ↥(rotations p q) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def probability (p q : ℕ) : Measure ↥(rotations p q) := Measure.haarMeasure (whole p q)

instance probability_haar (p q : ℕ) : (probability p q).IsHaarMeasure := by
  unfold probability
  infer_instance

instance probability_one (p q : ℕ) : IsProbabilityMeasure (probability p q) :=
  ⟨Measure.haarMeasure_self (K₀ := whole p q)⟩

instance probability_symmetric (p q : ℕ) : (probability p q).IsInvInvariant := by
  let μ := probability p q
  let f := fun y : ↥(rotations p q) × ↥(rotations p q) ↦ y.1⁻¹ * y.2
  have h : MeasurePreserving f (μ.prod μ) μ :=
    measurePreserving_snd.comp (measurePreserving_prod_inv_mul μ μ)
  have hs : Inv.inv ∘ f = f ∘ Prod.swap := by ext1 y; simp [f]
  have hi := (h.comp Measure.measurePreserving_swap).map_eq
  rw [← hs,← Measure.map_map measurable_inv h.measurable,h.map_eq] at hi
  exact ⟨hi⟩

end Upq.Cartan
end
