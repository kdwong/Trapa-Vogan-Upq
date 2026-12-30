import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import AlgebraicFPP.HCObject

/-! Invariant Hermitian forms on objects of the Harish–Chandra category.
All forms are defined on the underlying vector space of the given object. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace ClassicalFPP.ABPTV

universe u
variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation) (X : HC.{u} R.pair)

/-- Evaluation at a real point of the compact group. -/
def actAtRealPoint (k : A₀ →ₐ[ℝ] ℝ) : X.obj.V →ₗ[ℂ] X.obj.V :=
  letI := (inCoordinates (P := P.pairCoordinates) R X).coaction
  TauCeti.Comodule.coactComponent (complexPoint A₀ k).toLinearMap

/-- Hermitian forms invariant under the real points of the compact
group and infinitesimally invariant under the real Lie algebra. -/
abbrev InvariantHermitianForm :=
  { h : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ //
    h.IsSymm ∧
    (∀ (k : A₀ →ₐ[ℝ] ℝ) v w, h (actAtRealPoint R X k v) (actAtRealPoint R X k w) = h v w) ∧
    (∀ (Y : g₀) v w, h (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) w +
      h v (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) w) = 0) }

namespace InvariantHermitianForm

variable {R X} (H : InvariantHermitianForm R X)

abbrev toForm : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ := H.val

abbrev Nondegenerate : Prop := H.toForm.Nondegenerate

def PositiveDefinite : Prop := ∀ v : X.obj.V, v ≠ 0 → 0 < (H.toForm v v).re

theorem nondegenerate_of_positiveDefinite (h : H.PositiveDefinite) : H.Nondegenerate := by
  constructor
  · intro v hv
    by_contra hn
    simpa only [hv v, Complex.zero_re, lt_self_iff_false] using h v hn
  · intro v hv
    by_contra hn
    simpa only [hv v, Complex.zero_re, lt_self_iff_false] using h v hn

end InvariantHermitianForm

def IsHermitian : Prop := ∃ H : InvariantHermitianForm R X, H.Nondegenerate

def IsUnitarizable : Prop := ∃ H : InvariantHermitianForm R X, H.PositiveDefinite

theorem simple_iff_irreducible : Simple X ↔ (inCoordinates (P := P.pairCoordinates) R X).IsIrreducible :=
  inCoordinates_simple (P := P.pairCoordinates) R X

theorem admissible : HasFiniteMultiplicities (inCoordinates (P := P.pairCoordinates) R X).coaction :=
  Representations.admissible (P := P.pairCoordinates) (R := R) X.obj
    (X.obj.isHC_iff.mp X.property)

end ClassicalFPP.ABPTV
