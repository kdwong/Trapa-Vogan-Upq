import ClassicalFPP.ActionCoinvariantDual
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.RationalComoduleExact

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W U : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (hB : AlgebraicPointsSeparate B)
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))

include hf in
/-- The span of the Lie action images is stable under the compact algebraic points. -/
theorem actionCoinvariantRelations_atPoint_mem (p : B →ₐ[ℂ] ℂ) {u : U}
    (hu : u ∈ actionCoinvariantRelations ρ) : atPoint p d u ∈ actionCoinvariantRelations ρ := by
  induction hu using Submodule.iSup_induction' with
  | zero => simpa only [map_zero] using (actionCoinvariantRelations ρ).zero_mem
  | add u v _ _ hu hv => simpa only [map_add] using (actionCoinvariantRelations ρ).add_mem hu hv
  | mem x v hv =>
    obtain ⟨u, rfl⟩ := hv
    rw [hf]
    exact (le_iSup (fun x ↦ LinearMap.range (ρ x)) (atPoint p c x)) ⟨atPoint p d u, rfl⟩

/-- The Lie action-image subspace with its restricted rational compact coaction. -/
def rationalActionCoinvariantSubcomodule :
    letI := d
    TauCeti.Subcomodule ℂ B U :=
  subcomoduleOfAlgebraicPoints hB d (actionCoinvariantRelations ρ)
    (fun p _ hu ↦ actionCoinvariantRelations_atPoint_mem c d ρ hf p hu)

/-- The rational compact coaction on Lie algebra coinvariants. -/
abbrev actionCoinvariantComodule : TauCeti.Comodule ℂ B (ActionCoinvariants ρ) :=
  letI := d
  quotient (rationalActionCoinvariantSubcomodule c d ρ hB hf)

/-- The canonical projection to Lie coinvariants is rationally equivariant. -/
def actionCoinvariantProjection :
    letI := d
    letI := actionCoinvariantComodule c d ρ hB hf
    Hom ℂ B U (ActionCoinvariants ρ) :=
  letI := d
  quotientMap (rationalActionCoinvariantSubcomodule c d ρ hB hf)

@[simp] theorem actionCoinvariantProjection_toLinearMap :
    letI := d
    letI := actionCoinvariantComodule c d ρ hB hf
    (actionCoinvariantProjection c d ρ hB hf).toLinearMap = (actionCoinvariantRelations ρ).mkQ := rfl

@[simp] theorem actionCoinvariant_atPoint_mkQ (p : B →ₐ[ℂ] ℂ) (u : U) :
    atPoint p (actionCoinvariantComodule c d ρ hB hf) ((actionCoinvariantRelations ρ).mkQ u) =
      (actionCoinvariantRelations ρ).mkQ (atPoint p d u) := by
  letI := d
  letI := actionCoinvariantComodule c d ρ hB hf
  exact atPoint_natural p (actionCoinvariantRelations ρ).mkQ
    (actionCoinvariantProjection c d ρ hB hf).map_coact u

end ClassicalFPP.LieCochain
