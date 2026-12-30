import ClassicalFPP.TopLieChainCycles
import ClassicalFPP.RationalRelativeChain
import ClassicalFPP.ExteriorCoefficientHom
import ClassicalFPP.CoinvariantQuotient

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W U : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (hB : AlgebraicPointsSeparate B)
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))

local instance rationalTopCycleExteriorChainsAddCommGroup {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    AddCommGroup (Chains W E n) := TensorProduct.addCommGroup

private theorem atPoint_surjective (p : B →ₐ[ℂ] ℂ) : Function.Surjective (atPoint p c) := by
  letI := c
  let E := LinearMap.equivOfIsUnitDet (f := atPoint p c) (by
    rw [det_atPoint p c]
    exact (isUnit_det_coefficientMatrix (C := B) (Module.finBasis ℂ W)).map p)
  intro x
  obtain ⟨y, hy⟩ := E.surjective x
  exact ⟨y, by simpa only [E, LinearMap.equivOfIsUnitDet_apply] using hy⟩

include hf in
/-- Lie-invariant coefficient vectors form a stable subspace for every compact algebraic point. -/
theorem actionInvariantSubmodule_atPoint_mem (p : B →ₐ[ℂ] ℂ) {u : U}
    (hu : u ∈ actionInvariantSubmodule ρ) : atPoint p d u ∈ actionInvariantSubmodule ρ := by
  rw [mem_actionInvariantSubmodule] at hu ⊢
  intro x
  obtain ⟨y, rfl⟩ := atPoint_surjective c p x
  rw [← hf p y u, hu y, map_zero]

/-- The rational compact coaction restricted to Lie-invariant coefficient vectors. -/
def rationalActionInvariantSubcomodule :
    letI := d
    TauCeti.Subcomodule ℂ B U :=
  subcomoduleOfAlgebraicPoints hB d (actionInvariantSubmodule ρ)
    (fun p _ hu ↦ actionInvariantSubmodule_atPoint_mem c d ρ hf p hu)

abbrev actionInvariantComodule : TauCeti.Comodule ℂ B (actionInvariantSubmodule ρ) :=
  letI := d
  (rationalActionInvariantSubcomodule c d ρ hB hf).instComodule

local notation "cI" => actionInvariantComodule c d ρ hB hf

/-- The invariant coefficient inclusion is colinear. -/
theorem actionInvariantSubmodule_colinear :
    ((actionInvariantSubmodule ρ).subtype.rTensor B).comp (cI).coact =
      d.coact.comp (actionInvariantSubmodule ρ).subtype :=
  letI := d
  (TauCeti.Subcomodule.subtype (rationalActionInvariantSubcomodule c d ρ hB hf)).map_coact

variable (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hsk : ∀ x y, b y x = -b x y)
  (htrace : ∀ x, LinearMap.trace ℂ W (b x) = 0)

include hB hg hf hsk in
/-- The outgoing boundary, including degree zero, respects the rational compact coaction. -/
theorem topDegreeBoundary_colinear (m : ℕ) :
    (topDegreeBoundary ρ b m).rTensor B ∘ₗ (rationalChainComodule c d m).coact =
      (rationalChainComodule c d (m - 1)).coact ∘ₗ topDegreeBoundary ρ b m := by
  cases m with
  | zero => simp only [topDegreeBoundary, LinearMap.rTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  | succ n => exact exteriorBoundary_colinear c d ρ b hB hg hf hsk n

/-- Top cycles have the restricted rational compact coaction. -/
def rationalTopCycleSubcomodule (m : ℕ) :
    letI := rationalChainComodule c d m
    TauCeti.Subcomodule ℂ B (Chains W U m) :=
  letI := rationalChainComodule c d m
  letI := rationalChainComodule c d (m - 1)
  RationalComodule.kernel
    (⟨topDegreeBoundary ρ b m, topDegreeBoundary_colinear c d ρ hB hf b hg hsk m⟩ :
      Hom ℂ B (Chains W U m) (Chains W U (m - 1)))

abbrev topCycleComodule (m : ℕ) : TauCeti.Comodule ℂ B (LinearMap.ker (topDegreeBoundary ρ b m)) :=
  letI := rationalChainComodule c d m
  (rationalTopCycleSubcomodule c d ρ hB hf b hg hsk m).instComodule

local notation "cZ" => topCycleComodule c d ρ hB hf b hg hsk

private theorem cycleInclusion_colinear (m : ℕ) :
    ((LinearMap.ker (topDegreeBoundary ρ b m)).subtype.rTensor B).comp ((cZ) m).coact =
      (rationalChainComodule c d m).coact.comp (LinearMap.ker (topDegreeBoundary ρ b m)).subtype :=
  letI := rationalChainComodule c d m
  (TauCeti.Subcomodule.subtype (rationalTopCycleSubcomodule c d ρ hB hf b hg hsk m)).map_coact

private theorem invariantChainInclusion_colinear (m : ℕ) :
    (invariantChainInclusion ρ m).rTensor B ∘ₗ (rationalChainComodule c (cI) m).coact =
      (rationalChainComodule c d m).coact ∘ₗ invariantChainInclusion ρ m := by
  letI := cI
  letI := d
  letI := rationalChainComodule c (cI) m
  letI := rationalChainComodule c d m
  let f : Hom ℂ B (actionInvariantSubmodule ρ) U :=
    ⟨(actionInvariantSubmodule ρ).subtype, actionInvariantSubmodule_colinear c d ρ hB hf⟩
  exact (exteriorCoefficientHom c (cI) d f m).map_coact

set_option backward.isDefEq.respectTransparency false in
/-- The canonical determinant-to-cycle equivalence respects the rational compact coactions. -/
def topDegreeCyclesHom {m : ℕ} (hm : Module.finrank ℂ W = m) :
    letI := rationalChainComodule c (cI) m
    letI := (cZ) m
    Hom ℂ B (Chains W (actionInvariantSubmodule ρ) m) (LinearMap.ker (topDegreeBoundary ρ b m)) := by
  letI := rationalChainComodule c (cI) m
  letI := (cZ) m
  let e := topDegreeCyclesEquiv ρ b hsk htrace hm
  refine ⟨e.toLinearMap, colinear_of_algebraicPoints hB
    (c := rationalChainComodule c (cI) m) (d := (cZ) m) e.toLinearMap ?_⟩
  intro p z
  apply Subtype.ext
  calc
    (e (atPoint p (rationalChainComodule c (cI) m) z) : Chains W U m) =
        invariantChainInclusion ρ m (atPoint p (rationalChainComodule c (cI) m) z) :=
      topDegreeCyclesEquiv_coe ρ b hsk htrace hm _
    _ = atPoint p (rationalChainComodule c d m) (invariantChainInclusion ρ m z) :=
      (atPoint_natural p (invariantChainInclusion ρ m) (invariantChainInclusion_colinear c d ρ hB hf m) z).symm
    _ = atPoint p (rationalChainComodule c d m) (e z : Chains W U m) :=
      congrArg (atPoint p (rationalChainComodule c d m)) (topDegreeCyclesEquiv_coe ρ b hsk htrace hm z).symm
    _ = (atPoint p ((cZ) m) (e z) : Chains W U m) :=
      atPoint_natural p (LinearMap.ker (topDegreeBoundary ρ b m)).subtype
        (cycleInclusion_colinear c d ρ hB hf b hg hsk m) (e z)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical top-cycle equivalence descends to rational compact coinvariants. -/
def compactTopDegreeCyclesEquiv {m : ℕ} (hm : Module.finrank ℂ W = m) :
    letI := rationalChainComodule c (cI) m
    letI := (cZ) m
    CompactHecke.RationalCoinvariants (C := B) (V := Chains W (actionInvariantSubmodule ρ) m) ≃ₗ[ℂ]
      CompactHecke.RationalCoinvariants (C := B) (V := LinearMap.ker (topDegreeBoundary ρ b m)) := by
  letI := rationalChainComodule c (cI) m
  letI := (cZ) m
  let e := topDegreeCyclesEquiv ρ b hsk htrace hm
  let f := topDegreeCyclesHom c d ρ hB hf b hg hsk htrace hm
  exact CompactHecke.coinvariantEquivOfSurjective f e.surjective
    (by change LinearMap.ker e.toLinearMap ≤ _
        rw [LinearMap.ker_eq_bot.mpr e.injective]
        exact bot_le)

end ClassicalFPP.LieCochain
