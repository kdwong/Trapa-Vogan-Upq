import SharedGK.Modules.Basic
import SharedGK.LowestTypes.AlgebraicActions
import SharedGK.Comparison.CanonicalRight
import SharedGK.Subquotients.SubquotientCriterion

/-! Identification of a selected constituent with an irreducible induced object. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (hb : RationalComodule.IsLinearlyReductive.{0} B)

local notation "H" => ambient P ha
local notation "R" => ambientPresentation P ha
local notation "I" => induced Q ha hb

/-- The resolution and adjunction description in the range hypotheses
is equivalent to isomorphism with the actual right derived functor. -/
theorem isCohomologicallyInduced_iff (n : ℕ) (Z : GK.{0} (levi Q hb))
    (X : GK.{0} H) :
    letI := R
    letI := restrictedPresentation Q hb
    Q.IsCohomologicallyInduced n Z X ↔ Nonempty (X ≅ I n Z) := by
  letI := R
  letI := restrictedPresentation Q hb
  refine (Q.isCohomologicallyInduced_iff_nonempty_iso_right n Z X).trans ?_
  let e := rightInductionIso Q ha hb n Z
  exact ⟨fun ⟨f⟩ ↦ ⟨f ≪≫ e⟩,
    fun ⟨f⟩ ↦ ⟨f ≪≫ e.symm⟩⟩

/-- The same equivalence on the underlying object of a Harish–Chandra module. -/
theorem isCohomologicallyInduced_iff_hc (n : ℕ) (Z : GK.{0} (levi Q hb))
    (X : HC.{0} H) :
    letI := R
    letI := restrictedPresentation Q hb
    Q.IsCohomologicallyInduced n Z X.obj ↔ Nonempty (X.obj ≅ I n Z) :=
  isCohomologicallyInduced_iff Q ha hb n Z X.obj

end ClassicalFPP.ABPTV
