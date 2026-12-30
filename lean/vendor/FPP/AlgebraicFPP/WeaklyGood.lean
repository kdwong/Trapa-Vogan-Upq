import AlgebraicFPP.InductionPresentation
import AlgebraicFPP.HCObject
import SharedGK.LowestTypes.GoodRange

/-! The weakly good hypothesis in Theorem 1.1, including the walls. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (X : HC.{0} (ambient P ha)) [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)

local notation "R" => ambientPresentation P ha
local notation "T" => restrictedPresentation Q hb

/-- The inducing object belongs to the Harish–Chandra subcategory.
The isomorphism is taken in the category of all algebraic modules. -/
def WeaklyGoodAt : Prop :=
  letI := T
  ∃ (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h), Simple Z ∧
    Q.HasLeviInfinitesimalCharacter Z.obj ξ ∧
    (∀ β, 0 ≤ Q.shiftedPairing ξ β) ∧
    Nonempty (X.obj ≅ (rightInduction Q ha hb Q.degree).obj Z.obj)

/-- A proper weakly good realization allows every proper θ-stable parabolic. -/
def HasProperWeaklyGood : Prop :=
  ∃ (B : Type) (hB : CommRing B) (_hHopf : @HopfAlgebra ℂ B _ hB.toSemiring)
    (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
    WeaklyGoodAt ha X Q hb

set_option maxHeartbeats 900000 in
/-- The resolution description and the derived functor give the same realization
with the prescribed infinitesimal character, even on a wall. -/
theorem weaklyGoodAt_iff : WeaklyGoodAt ha X Q hb ↔
    letI := R
    letI := T
    ∃ (Z : Representations.{0} Q.leviPair) (ξ : Module.Dual ℂ Q.C.h),
      Z.IsHarishChandra ∧ Z.IsIrreducible ∧ Q.HasLeviInfinitesimalCharacter Z ξ ∧
      (∀ β, 0 ≤ Q.shiftedPairing ξ β) ∧
      Q.IsCohomologicallyInduced Q.degree Z X.obj := by
  letI := R
  letI := T
  constructor
  · rintro ⟨Z,ξ,hs,hχ,hpos,e⟩
    refine ⟨Z.obj,ξ,Z.obj.isHC_iff.mp Z.property,?_,hχ,hpos,
      (isCohomologicallyInduced_iff Q ha hb Q.degree Z.obj X.obj).mpr e⟩
    apply (Representations.simple_iff (P := Q.leviPair) Z.obj).mpr
    exact (GK.simple_iff Z.obj).mp ((HC.simple_iff Z).mp hs)
  · rintro ⟨W,ξ,hW,hi,hχ,hpos,hiX⟩
    let Z : HC.{0} (levi Q hb) := ⟨W,W.isHC_iff.mpr hW⟩
    refine ⟨Z,ξ,?_,hχ,hpos,
      (isCohomologicallyInduced_iff Q ha hb Q.degree W X.obj).mp hiX⟩
    exact (HC.simple_iff Z).mpr ((GK.simple_iff W).mpr (W.simple_iff.mp hi))

/-- Linear reductivity of the compact Levi subgroups. -/
def ReductiveLevis (P : CartanPair A₀ g₀) : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B], ProperThetaStableParabolic P B →
    IsLinearlyReductive.{0} B

end ClassicalFPP.ABPTV
