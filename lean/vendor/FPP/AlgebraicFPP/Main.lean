import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCInvariant
import AlgebraicFPP.HCRealization
import AlgebraicFPP.CompactSubgroup
import ClassicalFPP.CartanHermitianCore

/-! Theorem 1.1 in the Serre subcategory of algebraic Harish–Chandra modules. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}


variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))

local notation "R" => ambientPresentation P ha

/-- The first-level conclusion for every irreducible Hermitian object of the given pair. -/
def FirstLevelAssertion : Prop :=
  ∀ (X : HC.{0} (ambient P ha)) (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (Λ : C.DominantRealParameter), Simple X → HermitianOn R X H →
    HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    ¬ HasProperWeaklyGood ha X → Λ.OutsideFPP →
    IndefiniteOn H (firstLevel R D X)

/-- The same assertion for a fixed presentation of the compact group.
Both the module and its underlying vector space are unchanged. -/
def PresentedFirstLevelAssertion [T : P.pairCoordinates.Presentation] : Prop :=
  ∀ (X : HC.{0} T.pair) (H : InvariantHermitianForm (P := P) T X)
    (Λ : C.DominantRealParameter), (inCoordinates (P := P.pairCoordinates) T X).IsIrreducible →
    H.Nondegenerate → HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    ¬ HasProperWeaklyGoodRangeRealization (P := P) T X → Λ.OutsideFPP →
    IndefiniteOn H.toForm (firstLevel T D X)

theorem firstLevelAssertion_of_presented
    (h : PresentedFirstLevelAssertion (P := P) (T := R) D C) : FirstLevelAssertion ha D C := by
  letI := R
  intro X H Λ hs hH hχ hno hout
  letI : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  letI : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  let b := (invariantFormEquiv R X).symm ⟨H,hH.2.1⟩
  exact h X b Λ ((simple_iff_irreducible R X).mp hs) hH.2.2 hχ
    (mt (weaklyGoodRange_iff ha X).mp hno) hout

theorem presented_of_firstLevelAssertion (h : FirstLevelAssertion ha D C) :
    PresentedFirstLevelAssertion (P := P) (T := R) D C := by
  letI := R
  intro X b Λ hs hb hχ hno hout
  letI : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  letI : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  refine h X b.toForm Λ ((simple_iff_irreducible R X).mpr hs)
    ⟨X.obj.isHC_iff.mp X.property, (invariantFormEquiv R X b).property, hb⟩ hχ ?_ hout
  rintro ⟨B,hB,hB',Q,hQ,Z,ξ,hZ,hξ,hpos,e⟩
  letI := restrictedPresentation Q hQ
  have hc := (isCohomologicallyInduced_iff Q ha hQ Q.degree Z.obj X.obj).mpr e
  exact hno ⟨B,hB,hB',Q,restrictedPresentation Q hQ,Z,ξ,hZ,hξ,hpos,
    (Q.isCohomologicallyInduced_iff_nonempty_iso_right Q.degree Z.obj X.obj).mp hc⟩

theorem firstLevelAssertion_iff :
    FirstLevelAssertion ha D C ↔ PresentedFirstLevelAssertion (P := P) (T := R) D C :=
  ⟨presented_of_firstLevelAssertion ha D C, firstLevelAssertion_of_presented ha D C⟩

/-- Theorem 1.1 for the prescribed maximal compact subgroup of the real form.
Finite generation and linear reductivity of its compact coordinate algebra
follow from the subgroup and hence do not enter as additional hypotheses. -/
def Theorem11 (G₀ : Type) [CommRing G₀] [HopfAlgebra ℝ G₀]
    [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G₀)]
    (G : ClassicalLinearRealGroup G₀) : Prop :=
  letI := G.simple
  ∀ (K₀ : Type) [CommRing K₀] [HopfAlgebra ℝ K₀]
    (P : CartanPair K₀ (AlgebraicGroupLieAlgebra ℝ G₀))
    (D : CompactWeightData P),
    letI := P.complex_isKilling
    ∀ (C : PositiveCartan (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ G₀)),
    ∀ h : G.HasCompactPair P, D.HasKillingNorm →
      letI := ClassicalLinearRealGroup.HasCompactPair.finite_type (G := G) h
      FirstLevelAssertion (ClassicalLinearRealGroup.HasCompactPair.reductive (G := G) h) D C

end ClassicalFPP.ABPTV
