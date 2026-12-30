import SharedGK.Modules.Basic
import ClassicalFPP.CompactHeckeComodule
import ClassicalFPP.PairHeckeMultipliers

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g V : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ℋ" => algebra D hD hfin P hP
local notation "j" => tensorQuotient D hD hfin P hP

/-- A compact Hecke functional acts on a joint module through its tensor with the enveloping unit. -/
def compactInclusion : ℛ →ₙₐ[ℂ] ℋ := by
  let L : ℛ →ₗ[ℂ] ℋ := (j).comp (TensorProduct.mk ℂ 𝕌 ℛ 1)
  exact
    { toFun := L
      map_zero' := map_zero L
      map_add' := map_add L
      map_smul' := map_smul L
      map_mul' := fun f k ↦ (quotient_mul_compact_tmul D hD hfin P hP 1 f k).symm }

theorem compactInclusion_apply (f : ℛ) :
    compactInclusion D hD hfin P hP f = j (1 ⊗ₜ[ℂ] f) := rfl

variable (a : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ V)
  (ha : ∀ (v : V), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    a (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) v = v)

/-- A pair Hecke module with compact local identities carries a rational compact coaction. -/
@[instance_reducible] def compactCoaction : TauCeti.Comodule ℂ C V :=
  CompactHecke.rationalCoaction D hD hfin (a.comp (compactInclusion D hD hfin P hP)) ha

theorem compactCoaction_component (f : ℛ) (v : V) :
    LinearMap.tensorComponent (f : WithConv (C →ₗ[ℂ] ℂ)).ofConv
      ((compactCoaction D hD hfin P hP a ha).coact v) = a (j (1 ⊗ₜ[ℂ] f)) v :=
  CompactHecke.rationalCoaction_component D hD hfin (a.comp (compactInclusion D hD hfin P hP)) ha f v

end ClassicalFPP.PairHecke
