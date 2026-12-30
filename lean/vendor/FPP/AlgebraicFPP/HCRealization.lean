import SharedGK.RationalRepresentations.Reductivity
import AlgebraicFPP.HCForms
import AlgebraicFPP.HarishChandraStages

/-! Good and weakly good realizations in the full subcategory of
Harish–Chandra modules. The choice of coordinates for the compact Levi
does not change the parameter or the realization. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation) (X : HC.{u} R.pair)

/-- The representation is isomorphic to middle-degree induction from
a simple Harish–Chandra module on a proper Levi. The parameter is shifted
by the half-sum of the nilradical roots before the inequalities are tested. -/
private def HasProperRangeRealization (positive : ℝ → Prop) : Prop :=
  letI := R
  ∃ (B : Type u) (hB : CommRing B) (_ : @HopfAlgebra ℂ B _ hB.toSemiring)
    (Q : ProperThetaStableParabolic P B) (S : Q.ambientPair.Presentation),
    letI := S
    ∃ (Z : HC.{u} Q.leviPresentation.pair) (ξ : Module.Dual ℂ Q.C.h), Simple Z ∧
      Q.HasLeviInfinitesimalCharacter Z.obj ξ ∧
      (∀ β, positive (Q.shiftedPairing ξ β)) ∧
      Nonempty (X.obj ≅ Q.rightCohomologicalInduction Q.degree Z.obj)

/-- The open good range. -/
def HasProperGoodRangeRealization : Prop := HasProperRangeRealization R X (0 < ·)

/-- The closed weakly good range. -/
def HasProperWeaklyGoodRangeRealization : Prop := HasProperRangeRealization R X (0 ≤ ·)

theorem HasProperGoodRangeRealization.weaklyGood
    {R : P.pairCoordinates.Presentation} {X : HC.{u} R.pair}
    (h : HasProperGoodRangeRealization R X) : HasProperWeaklyGoodRangeRealization R X := by
  letI := R
  obtain ⟨B,hB,hH,Q,S,Z,ξ,hs,hχ,hpos,e⟩ := h
  exact ⟨B,hB,hH,Q,S,Z,ξ,hs,hχ,fun β ↦ (hpos β).le,e⟩

section Canonical

variable {A₁ g₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
  [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₁)]
  {G : CartanPair A₁ g₁} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₁))
  (Y : HC.{0} (ambient G ha))

/-- Comparison of the two descriptions of the derived functor on the
same Harish–Chandra object. No regularity of the parameter is required. -/
theorem weaklyGoodRange_iff :
    HasProperWeaklyGoodRangeRealization (ambientPresentation G ha) Y ↔
    HasProperWeaklyGood ha Y := by
  letI := ambientPresentation G ha
  constructor
  · rintro ⟨B,hB,hH,Q,S,Z,ξ,hs,hχ,hpos,e⟩
    letI := S
    have hL : IsLinearlyReductive.{0} B := S.linearReductivity
    have hI : Representations.IsIrreducible (P := Q.leviPair) Z.obj :=
      (Representations.simple_iff (P := Q.leviPair) Z.obj).mpr
        ((GK.simple_iff Z.obj).mp ((HC.simple_iff Z).mp hs))
    have hm : Q.IsCohomologicallyInduced Q.degree Z.obj Y.obj :=
      (Q.isCohomologicallyInduced_iff_nonempty_iso_right Q.degree Z.obj Y.obj).mpr e
    obtain ⟨W,hw,hi,hχ',hW⟩ := Q.change_inducing_presentation (restrictedPresentation Q hL)
      (Z.obj.isHC_iff.mp Z.property) hI hχ hm
    let T : HC.{0} (levi Q hL) := ⟨W,W.isHC_iff.mpr hw⟩
    have ht : Simple T := (HC.simple_iff T).mpr ((GK.simple_iff W).mpr
      ((Representations.simple_iff (P := Q.leviPair) (R := leviPresentation Q hL) W).mp hi))
    exact ⟨B,hB,hH,Q,hL,T,ξ,ht,hχ',hpos,
      (isCohomologicallyInduced_iff Q ha hL Q.degree W Y.obj).mp hW⟩
  · rintro ⟨B,hB,hH,Q,hb,Z,ξ,hs,hχ,hpos,e⟩
    letI := restrictedPresentation Q hb
    have h := (isCohomologicallyInduced_iff Q ha hb Q.degree Z.obj Y.obj).mpr e
    exact ⟨B,hB,hH,Q,restrictedPresentation Q hb,Z,ξ,hs,hχ,hpos,
      (Q.isCohomologicallyInduced_iff_nonempty_iso_right Q.degree Z.obj Y.obj).mp h⟩

end Canonical
end ClassicalFPP.ABPTV
