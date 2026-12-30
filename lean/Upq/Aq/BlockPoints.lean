import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.RationalPointSeparation
import AlgebraicFPP.BlockMatrixQuotient
import ClassicalFPP.PairCoordinateTransport
import Upq.Aq.CoordinatesMap
import ClassicalFPP.PairRestrictedDualRestriction
import AlgebraicFPP.ClosedCompactRestriction

/-! # The compact Levi action on the ambient Lie algebra -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

/-- The coordinate algebra of a complex affine group of finite type is reduced.
Consequently its complex points separate regular functions. -/
theorem separates_of_finiteType (B : Type*) [CommRing B] [HopfAlgebra ℂ B]
    [Algebra.FiniteType ℂ B] : AlgebraicPointsSeparate B := by
  let : IsReduced B := isReduced_finiteType_hopf
  exact algebraicPointsSeparate_of_reduced_finiteType B

/-- The quotient by the off-block coordinates, with its rational points. -/
structure Realized (d : Layout J p q) (G : UnitaryPair p q) (B : Type)
    [CommRing B] [HopfAlgebra ℂ B] where
  restrict : (ℂ ⊗[ℝ] G.A₀) →ₐc[ℂ] B
  separates : AlgebraicPointsSeparate B
  surj : Function.Surjective restrict
  ker : RingHom.ker restrict.toAlgHom.toRingHom = d.compactIdeal G

/-- The algebraic block subgroup has the prescribed ideal of off-block entries. -/
theorem Layout.exists_realized {J : Columns} (d : Layout J p q) (G : UnitaryPair p q) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B), Nonempty (Realized d G B) := by
  let M := unitaryCoordinatePointMatrix G.coords
  obtain ⟨B,_,_,r,hr,hk⟩ := exists_block_matrix_quotient G.algebraic.separates
    G.coords.compactCoordinateMatrix (map_one M) (map_mul M) d.block
  let := Layout.finite_type G
  let := Algebra.FiniteType.of_surjective r.toAlgHom hr
  exact ⟨B,_,_,⟨⟨r,separates_of_finiteType B,hr,hk⟩⟩⟩

namespace Realized
open Layout
variable {d : Layout J p q} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (L : Realized d G B)
attribute [local instance] AlgHom.convGroup

theorem off (i j) (h : d.block i ≠ d.block j) :
    L.restrict (G.coords.compactCoordinateMatrix i j) = 0 :=
  show G.coords.compactCoordinateMatrix i j ∈ RingHom.ker L.restrict.toAlgHom.toRingHom by
    rw [L.ker]
    exact Ideal.subset_span ⟨i,j,h,rfl⟩

def ambient : GKCoordinates B G.g :=
  ABPTV.compactPullback G.pair L.restrict

def compact : GKCoordinates.CompactRestriction G.pair L.ambient :=
  ABPTV.compactPullbackMap G.pair L.restrict

theorem ambient_entries (D : AlgebraicGroupLieAlgebra ℂ B) (i j) :
    G.coords.lie (L.ambient.inclusion D) i j =
      tangentFunctional B D (L.restrict (G.coords.compactCoordinateMatrix i j)) := by
  change G.coords.lie (G.pair.inclusion (coordinateTangentMap L.restrict D)) i j = _
  rw [MatrixPair.tangent,coordinateTangentMap_functional]
  rfl

theorem ambient_inclusion (D : AlgebraicGroupLieAlgebra ℂ B) :
    d.supported Eq (G.coords.lie (L.ambient.inclusion D)) := by
  intro i j h
  rw [ambient_entries,L.off i j h,map_zero]

abbrev points := Representations.restrictCompactPoints L.compact
abbrev matrix (k : WithConv (B →ₐ[ℂ] ℂ)) :=
  unitaryCoordinatePointMatrix G.coords (L.points k)

theorem matrix_apply (k : WithConv (B →ₐ[ℂ] ℂ)) (i j) :
    L.matrix k i j = k.ofConv (L.restrict (G.coords.compactCoordinateMatrix i j)) :=
  rfl

theorem matrix_diag (k : WithConv (B →ₐ[ℂ] ℂ)) : d.supported Eq (L.matrix k) := by
  intro i j h
  rw [matrix_apply,L.off i j h,map_zero]

theorem matrix_inv_mul (b : WithConv (B →ₐ[ℂ] ℂ)) :
    L.matrix b⁻¹ * L.matrix b = 1 := by
  unfold matrix
  rw [← map_mul, ← map_mul, inv_mul_cancel b, map_one, map_one]

end Realized
end Upq.Aq
end
