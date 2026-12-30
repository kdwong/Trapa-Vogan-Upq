import ClassicalFPP.SectionFiveQuaternionicCompactConnected
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.SectionFiveQuaternionicCompactTangent
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalFirstLevel

/-! Rational representations of the original compact quaternionic factor and their Lie modules. -/

noncomputable section

open scoped TensorProduct
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

/-- An irreducible rational representation of the original compact quaternionic
factor remains irreducible upon differentiation. -/
theorem quaternionicCompactType_lieIrreducible (r : ℕ)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra r)) :
    letI := τ.action
    let d := lieAction (Fin τ.dim → ℂ)
    letI : LieRingModule
      (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r))
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ
      (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r))
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
    LieModule.IsIrreducible ℂ
      (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r))
      (Fin τ.dim → ℂ) := by
  intro d
  letI := τ.action
  letI : FiniteDimensional ℂ
      (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)) :=
    Module.Finite.equiv (quaternionicCompactDefiningLieEquiv r).toLinearEquiv.symm
  exact lieIrreducible_of_simple_of_connected
    (quaternionicCompactAlgebraicPointsSeparate r)
    (quaternionicCompactCoordinate_connected r) τ.simple

/-- Every Lie-stable complex subspace of a rational representation of the original
compact quaternionic factor is a rational subrepresentation. -/
def quaternionicCompactLieStableSubcomodule (r : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) V]
    (S : Submodule ℂ V)
    (hS : ∀ (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)) v,
      v ∈ S → lieAction V D v ∈ S) :
    TauCeti.Subcomodule ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) V := by
  letI : FiniteDimensional ℂ
      (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)) :=
    Module.Finite.equiv (quaternionicCompactDefiningLieEquiv r).toLinearEquiv.symm
  exact lieStableSubcomoduleOfConnected
    (quaternionicCompactAlgebraicPointsSeparate r)
    (quaternionicCompactCoordinate_connected r) S hS

theorem quaternionicCompactLieStableSubcomodule_toSubmodule (r : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) V]
    (S : Submodule ℂ V)
    (hS : ∀ (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)) v,
      v ∈ S → lieAction V D v ∈ S) :
    (quaternionicCompactLieStableSubcomodule r S hS).toSubmodule = S := by
  letI : FiniteDimensional ℂ
      (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)) :=
    Module.Finite.equiv (quaternionicCompactDefiningLieEquiv r).toLinearEquiv.symm
  exact lieStableSubcomoduleOfConnected_toSubmodule
    (quaternionicCompactAlgebraicPointsSeparate r)
    (quaternionicCompactCoordinate_connected r) S hS

end ClassicalFPP.SectionFive
