import ClassicalFPP.SectionFiveQuaternionicCompactAlgebra
import ClassicalFPP.SectionFourOriginalCompactRationality
import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion

/-! Compactness of the original quaternionic compact real points. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry ClassicalFPP.SectionFour
open scoped CategoryTheory.MonObj TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "A₀" => quaternionicCompactCoordinateAlgebra r
local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "Y" => Spec (CommRingCat.of (compactSymplecticCoordinateAlgebra (r + r)))

private local instance : TopologicalSpace K := realPointsTopology X
private local instance : TopologicalSpace (points ℝ Y ℝ) := realPointsTopology Y

/-- The three-form stabilizer is a closed subgroup of the compact group
already treated in Section 4. -/
theorem compactSpace_quaternionicCompactRealPoints : CompactSpace K := by
  let f := specOverHom ℝ (quaternionicCompactRestriction r).hom.toAlgHom
  haveI : IsClosedImmersion f.left :=
    IsClosedImmersion.spec_of_surjective _ (quaternionicCompactRestriction_surjective r)
  letI : CompactSpace (points ℝ Y ℝ) := compactSpace_originalCompactRealPoints (r + r)
  exact (isClosedEmbedding_realPoints_closedImmersion f).compactSpace

/-- Every finite-dimensional rational representation of the original compact
quaternionic group admits a positive Hermitian form invariant under its
original real points. -/
theorem quaternionicCompact_exists_positive_invariant_form
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) :
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ k : K, ∀ v w,
        p (RationalComodule.atPoint (CompactRealPoints.pointHom A₀ k).ofConv c v)
          (RationalComodule.atPoint (CompactRealPoints.pointHom A₀ k).ofConv c w) = p v w) ∧
      ∀ v, v ≠ 0 → 0 < (p v v).re := by
  letI := compactSpace_quaternionicCompactRealPoints r
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : CompactSpace (⊤ : Subgroup K) :=
    isCompact_iff_compactSpace.mp (show IsCompact ((⊤ : Subgroup K) : Set K) from isCompact_univ)
  obtain ⟨p, hs, hi, hp⟩ :=
    CompactRealPoints.exists_positive_invariant_form A₀ (⊤ : Subgroup K) c
  exact ⟨p, hs, fun k v w ↦ hi ⟨k, trivial⟩ v w, hp⟩

end ClassicalFPP.SectionFive
