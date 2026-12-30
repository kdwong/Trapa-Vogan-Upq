import AlgebraicFPP.InductionInStages

/-! Induction from a Harish–Chandra object and its subquotients. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule
variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hb : IsLinearlyReductive.{0} B)

local notation "E" => ambientPresentation P ha
/-- A simple Harish–Chandra module on the Levi subgroup gives the
same shifted infinitesimal character in every presentation of that
subgroup. The subobject and its quotient are kept fixed. -/
theorem exists_stage_of_subquotient (X : HC.{0} (ambient P ha))
    (Z : HC.{0} Q.leviPresentation.pair) (ξ : Module.Dual ℂ Q.C.h)
    (hZ : Simple Z) (hχ : Q.HasLeviInfinitesimalCharacter Z.obj ξ) :
    letI := E
    X.obj.IsSubquotient (Q.rightCohomologicalInduction Q.degree Z.obj) →
    ∃ W : SubquotientAt ha X Q hb, W.parameter = ξ := by
  letI := E
  intro hs
  let M := Q.rightCohomologicalInduction Q.degree Z.obj
  have hm : Q.IsCohomologicallyInduced Q.degree Z.obj M :=
    (Q.isCohomologicallyInduced_iff_nonempty_iso_right Q.degree Z.obj M).mpr ⟨Iso.refl M⟩
  have hI : Representations.IsIrreducible (P := Q.leviPair) Z.obj :=
    (Representations.simple_iff (P := Q.leviPair) Z.obj).mpr
      ((GK.simple_iff Z.obj).mp ((HC.simple_iff Z).mp hZ))
  obtain ⟨W,hw,hi,hχ',hW⟩ := Q.change_inducing_presentation (restrictedPresentation Q hb)
    (Z.obj.isHC_iff.mp Z.property) hI hχ hm
  let T : HC.{0} (levi Q hb) := ⟨W,W.isHC_iff.mpr hw⟩
  have ht : Simple T := (HC.simple_iff T).mpr ((GK.simple_iff W).mpr
    ((Representations.simple_iff (P := Q.leviPair) (R := leviPresentation Q hb) W).mp hi))
  obtain ⟨e⟩ := (isCohomologicallyInduced_iff Q ha hb Q.degree W M).mp hW
  obtain ⟨U,i,p,hi,hp⟩ := hs
  refine ⟨⟨T,ξ,ht,hχ',U,i ≫ e.hom,p,?_,hp⟩,rfl⟩
  infer_instance

end ClassicalFPP.ABPTV
