import ClassicalFPP.PairSubquotients
import ClassicalFPP.RationalTangent
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g T : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup T] [Module ℂ T] [TauCeti.Comodule ℂ B T]
  (a : g →ₗ⁅ℂ⁆ Module.End ℂ T) (E : Submodule ℂ T)

local notation "SubC" => TauCeti.Subcomodule ℂ B T

/-- The largest rational subspace contained in E and preserved by the Lie action. -/
def stableCore : SubC :=
  sSup {S : SubC | S.toSubmodule ≤ E ∧ ∀ x v, v ∈ S → a x v ∈ S}

theorem stableCore_le : (stableCore (B := B) a E).toSubmodule ≤ E := by
  rw [stableCore, TauCeti.Subcomodule.sSup_toSubmodule]
  exact iSup_le fun S ↦ S.property.1

theorem action_mem_stableCore (x : g) {v : T} (hv : v ∈ stableCore (B := B) a E) :
    a x v ∈ stableCore (B := B) a E := by
  apply (show (stableCore (B := B) a E).toSubmodule ≤
      (stableCore (B := B) a E).toSubmodule.comap (a x) from ?_) hv
  simp only [stableCore, TauCeti.Subcomodule.sSup_toSubmodule]
  refine iSup_le fun S w hw ↦ ?_
  exact Submodule.mem_iSup_of_mem S (S.property.2 x w hw)

theorem le_stableCore {S : SubC} (hS : S.toSubmodule ≤ E) (ha : ∀ x v, v ∈ S → a x v ∈ S) :
    S ≤ stableCore (B := B) a E :=
  le_sSup ⟨hS, ha⟩

end ClassicalFPP.RationalComodule
