import LanglandsLean.AlgebraicGroups.LinearAlgebraicGroups.InvariantDerivations
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedComplement
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.LinearAlgebra.RootSystem.DynkinType

noncomputable section

open LieAlgebra
open Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The classical Dynkin types, with rank conventions from `DynkinType.Valid`. -/
def IsClassicalDynkinType : TauCeti.DynkinType → Prop
  | .A _ | .B _ | .C _ | .D _ => True
  | _ => False

/-- Each simple ideal has a classical root system. The condition is imposed on
the simple ideals separately, including for a complex group regarded as real. -/
def HasClassicalComplexLieAlgebra (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] : Prop :=
  ∀ J : LieIdeal ℂ g, IsAtom J →
    ∃ hK : IsKilling ℂ J,
      letI := hK
      ∃ (h : LieSubalgebra ℂ J) (hh : h.IsCartanSubalgebra),
        letI := hh
        ∃ (b : (IsKilling.rootSystem h).Base) (t : TauCeti.DynkinType),
          t.Valid ∧ IsClassicalDynkinType t ∧ TauCeti.HasCartanType _ b t

/-- The Lie algebra of an affine group in its coordinate algebra. -/
abbrev AlgebraicGroupLieAlgebra (k A : Type*) [CommRing k] [CommRing A]
    [Bialgebra k A] := leftInvariantDerivations k A

/-- The algebraic group condition on a real coordinate Hopf algebra. The
idempotent condition expresses connectedness of the affine scheme. -/
structure ClassicalLinearRealGroup (A : Type*) [CommRing A] [HopfAlgebra ℝ A]
    [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ A)] : Prop where
  finiteType : Algebra.FiniteType ℝ A
  connected : ∀ e : A, e * e = e → e = 0 ∨ e = 1
  simple : IsSimple ℝ (AlgebraicGroupLieAlgebra ℝ A)
  classicalType : HasClassicalComplexLieAlgebra (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ A)

section Pair

variable (A₀ g₀ : Type*) [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ A

/-- Evaluation at the identity takes a left-invariant derivation to a tangent
functional on the coordinate algebra. -/
abbrev tangentFunctional (B : Type*) [CommRing B] [Bialgebra ℂ B]
    (D : AlgebraicGroupLieAlgebra ℂ B) : B →ₗ[ℂ] ℂ :=
  (Coalgebra.counit : B →ₗ[ℂ] ℂ).comp D.val.toLinearMap

/-- Complexification of an algebraic real point along `ℝ → ℂ`. -/
def complexPoint (k : A₀ →ₐ[ℝ] ℝ) : A →ₐ[ℂ] ℂ :=
  AlgHom.liftEquiv ℝ ℂ A₀ ℂ ((Algebra.ofId ℝ ℂ).comp k)

/-- An algebraic Cartan pair with the specified real form of the compact
group. The adjoint coaction preserves the bracket and differentiates to
the bracket action of the compact Lie algebra. -/
structure CartanPair where
  theta : g₀ ≃ₗ⁅ℝ⁆ g₀
  isCartan : IsCartanInvolution theta
  inclusion : 𝔨 →ₗ⁅ℂ⁆ 𝔤
  injective_inclusion : Function.Injective inclusion
  range_eq_fixed : inclusion.range = complexifiedLieSubalgebra (fixedLieSubalgebra theta)
  adjoint : TauCeti.Comodule ℂ A 𝔤
  adjoint_bracket :
    letI := adjoint
    letI := TauCeti.Comodule.tensor (R := ℂ) (C := A) (M := 𝔤) (N := 𝔤)
    ∃ f : TauCeti.Comodule.Hom ℂ A (𝔤 ⊗[ℂ] 𝔤) 𝔤,
      f.toLinearMap = TensorProduct.lift (LieAlgebra.ad ℂ 𝔤).toLinearMap
  adjoint_differential :
    letI := adjoint
    ∀ (D : 𝔨) (Y : 𝔤),
      TauCeti.Comodule.coactComponent (tangentFunctional A D) Y = ⁅inclusion D, Y⁆

namespace CartanPair

variable {A₀ g₀} (P : CartanPair A₀ g₀)

abbrev kReal : LieSubalgebra ℝ g₀ := fixedLieSubalgebra P.theta

abbrev pReal : Submodule ℝ g₀ := Module.End.eigenspace P.theta.toLinearMap (-1)

abbrev k : LieSubalgebra ℂ 𝔤 := complexifiedLieSubalgebra P.kReal

abbrev p : Submodule ℂ 𝔤 := P.pReal.baseChange ℂ

theorem isCompl_k_p : IsCompl P.k.toSubmodule P.p := by
  change IsCompl (P.kReal.toSubmodule.baseChange ℂ) P.p
  exact isCompl_baseChangeSubmodules
    (involution_eigenspaces_isCompl P.theta P.isCartan.1)

end CartanPair
end Pair
end ClassicalFPP
