import Upq.Connected
import ClassicalFPP.CompactTypeExistence
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Density on finite-dimensional subspaces of a Harish–Chandra module

Connectedness of the complexified compact group gives simplicity under
the enveloping algebra. The scalar commutant theorem for admissible
representations then gives density over the complex numbers. -/

noncomputable section
open ClassicalFPP UniversalEnvelopingAlgebra
namespace Upq.UnitaryPair
open Aq.CompactProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
local notation "ρ" => lift ℂ (G.coords.matrixAction X)

/-- The Jacobson density theorem in matrix coordinates. -/
theorem envelopingDensity (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (S : Submodule ℂ X.V) [FiniteDimensional ℂ S] (T : Module.End ℂ X.V) :
    ∃ u, ∀ x ∈ S, ρ u x = T x := by
  let := Aq.finiteTangent G.pair
  let := X.envelopingModule
  let := X.envelopingScalarTower
  let := X.enveloping_isSimpleModule_of_connected G.algebraic.separates (connectedPair G) hi
  have := hi.1
  obtain ⟨τ,hτ⟩ := exists_occurring_compactType X.coaction
  have hEnd := X.envelopingEnd_scalar_of_finite_multiplicity τ.action G.algebraic.separates
    (connectedPair G) hi (X.finite_compactHom hc _ τ.action) hτ
  obtain ⟨a,ha⟩ := exists_smul_on_finite_subspace hEnd S.subtype (T.comp S.subtype) S.subtype_injective
  exact ⟨_, fun x hx ↦ (LinearMap.congr_fun (matrix_lift G X a) x).trans (ha ⟨x,hx⟩)⟩

end Upq.UnitaryPair
end
