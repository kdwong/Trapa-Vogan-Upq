import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerPolarization

/-! Invariant homogeneous polynomials on the tangent space of a symmetric pair. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
variable {g k : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g) (p : Submodule ℂ g)

/-- Infinitesimal invariance of a symmetric multilinear form at a Lie
algebra element. -/
def InvariantAt {n : ℕ} (f : Module.Dual ℂ (Sym[ℂ]^n g)) (X : g) : Prop :=
  ∀ x : Fin n → g,
    ∑ i, f (SymmetricPower.tprod ℂ (Function.update x i ⁅X,x i⁆)) = 0

/-- The value of a symmetric multilinear form on the diagonal. -/
def diagonalValue {n : ℕ} (f : Module.Dual ℂ (Sym[ℂ]^n g)) (X : g) : ℂ :=
  f (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X))

/-- Each homogeneous polynomial invariant under the compact Lie algebra
has the same restriction to the complement as an adjoint invariant
homogeneous polynomial of the same degree. -/
def InvariantExtension : Prop :=
  ∀ (n : ℕ) (f : Module.Dual ℂ (Sym[ℂ]^n g)), (∀ X : k, InvariantAt f (j X)) →
    ∃ F : Module.Dual ℂ (Sym[ℂ]^n g), (∀ X : g, InvariantAt F X) ∧
      ∀ Y ∈ p, diagonalValue F Y = diagonalValue f Y

end ClassicalFPP.ABPTV
