import ClassicalFPP.SectionFiveQuaternionicCompactEquivalence
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeConnected

/-! Connectedness of the original compact quaternionic factor after complexification. -/

noncomputable section

open AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- The complex symplectic group has connected prime spectrum. -/
theorem symplecticCoordinate_connectedSpace (r : ℕ) :
    ConnectedSpace (PrimeSpectrum (symplecticCoordinateAlgebra ℂ r)) := by
  letI : GeometricallyConnected (symplecticGroupScheme ℂ r).X.hom :=
    symplecticGroupScheme_geometricallyConnected ℂ r
  exact GeometricallyConnected.connectedSpace_of_subsingleton (symplecticGroupScheme ℂ r).X.hom

/-- The complex symplectic coordinate algebra has no nontrivial idempotents. -/
theorem symplecticCoordinate_connected (r : ℕ)
    (a : symplecticCoordinateAlgebra ℂ r) (ha : a * a = a) : a = 0 ∨ a = 1 := by
  letI : ConnectedSpace (PrimeSpectrum (symplecticCoordinateAlgebra ℂ r)) :=
    symplecticCoordinate_connectedSpace r
  have hi : IsIdempotentElem a := ha
  have hc : IsClopen ((PrimeSpectrum.basicOpen a : TopologicalSpace.Opens _) : Set _) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨a, hi, rfl⟩
  rcases isClopen_iff.mp hc with h0 | h1
  · left
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem hi (by simp [IsIdempotentElem])
    apply SetLike.ext'
    simpa [PrimeSpectrum.basicOpen_zero] using h0
  · right
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem hi (by simp [IsIdempotentElem])
    apply SetLike.ext'
    simpa [PrimeSpectrum.basicOpen_one] using h1

/-- The original quaternionic compact coordinate algebra is connected after
complexification, by its isomorphism with the symplectic coordinate algebra. -/
theorem quaternionicCompactCoordinate_connected (r : ℕ)
    (a : ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) (ha : a * a = a) :
    a = 0 ∨ a = 1 := by
  let f := (quaternionicCompactSymplecticHopfEquiv r).toAlgEquiv.symm
  have hf : f a * f a = f a := by rw [← map_mul, ha]
  rcases symplecticCoordinate_connected r (f a) hf with h0 | h1
  · left
    apply f.injective
    simpa only [map_zero] using h0
  · right
    apply f.injective
    simpa only [map_one] using h1

end ClassicalFPP.SectionFive
