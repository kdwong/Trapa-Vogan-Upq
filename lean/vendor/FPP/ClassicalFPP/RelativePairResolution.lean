import ClassicalFPP.RelativePairComplex
import ClassicalFPP.RationalInductionLift
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

noncomputable section

open CategoryTheory

namespace ClassicalFPP.LieCochain

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "boundary" => relativePairBoundary H P Q hP hi hB hinc hder
local notation "aug" => relativePairAugmentation H P Q hP hi hB hinc hder
local notation "triv" => relativePairTrivial P

/-- The standard relative complex is a projective resolution of the trivial algebraic joint module. -/
def relativePairProjectiveResolution (hQ : Function.Surjective Q.inclusion)
    (hred : RationalComodule.IsLinearlyReductive.{u} B) : ProjectiveResolution triv := by
  have hd : (K).d 1 0 = boundary 0 :=
    ChainComplex.of_d (relativeInducedPair H P Q hP hi hB hinc hder) boundary 0
  have hzero : (K).d 1 0 ≫ aug = 0 := by
    rw [hd]
    exact relativePairAugmentation_zero H P Q hP hi hB hinc hder
  let π := (ChainComplex.toSingle₀Equiv K triv).symm ⟨aug, hzero⟩
  refine { complex := K
           projective := ?_
           π := π
           quasiIso := ⟨?_⟩ }
  · intro n
    let Z := relativeExteriorGKModule H P Q hP hi hB hinc hder n
    let _ : FiniteDimensional ℂ Z.V := inferInstanceAs (FiniteDimensional ℂ (⋀[ℂ]^n (g ⧸ H.toSubmodule)))
    exact RationalInduction.pairInduced_projective H P Q Z hP hi hinc hder hQ hred
  · intro j
    cases j with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · let _ := relativePairAugmentation_epi H P Q hP hi hB hinc hder
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨relativePairAugmentation_exact H P Q hP hi hB hinc hder, inferInstance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            simp only [hd]
            exact (Category.id_comp (boundary 0)).trans (Category.comp_id (boundary 0)).symm)
          (by
            simp only [π, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
            exact (Category.id_comp aug).trans (Category.comp_id aug).symm)
      all_goals rfl
    | succ j =>
      rw [quasiIsoAt_iff_exactAt']
      · exact relativePairComplex_exactAt_succ H P Q hP hi hB hinc hder j
      · exact ChainComplex.exactAt_succ_single_obj triv j

end ClassicalFPP.LieCochain
