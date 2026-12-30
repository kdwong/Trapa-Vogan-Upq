import ClassicalFPP.SectionFourSymplecticComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling
import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots

/-! The complex symplectic Cartan and Killing form, by the existing real results. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

instance minusculeComplexIsKilling : IsKilling ℂ (LieAlgebra.Symplectic.sp I ℂ) := by
  let : IsKilling ℝ (LieAlgebra.Symplectic.sp I ℝ) := isKilling_sp
  let : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp I ℝ) := isKilling_complexification
  exact (SectionFour.symplecticComplexification (I := I)).isKilling

def minusculeCartan : LieSubalgebra ℂ (LieAlgebra.Symplectic.sp I ℂ) :=
  (complexifiedLieSubalgebra (symplecticDiagonalCartan (ι := I))).map
    (SectionFour.symplecticComplexification (I := I)).toLieHom

instance minusculeCartan_isCartan : (minusculeCartan (I := I)).IsCartanSubalgebra := by
  let : (symplecticDiagonalCartan (ι := I)).IsCartanSubalgebra :=
    isCartanSubalgebra_symplecticDiagonalCartan
  let : IsKilling ℝ (LieAlgebra.Symplectic.sp I ℝ) := isKilling_sp
  let : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp I ℝ) := isKilling_complexification
  let : (complexifiedLieSubalgebra (symplecticDiagonalCartan (ι := I))).IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedLieSubalgebra _
  exact Langlands.RootData.isCartanSubalgebra_map_of_lieEquiv _
    (SectionFour.symplecticComplexification (I := I))

theorem minusculeComplexification_symm (X : LieAlgebra.Symplectic.sp I ℂ) :
    SectionFour.symplecticComplexification.symm X =
      (1 : ℂ) ⊗ₜ[ℝ] SectionFour.symplecticComplexPart Complex.reLm X +
        Complex.I ⊗ₜ[ℝ] SectionFour.symplecticComplexPart Complex.imLm X := by
  apply (SectionFour.symplecticComplexification (I := I)).injective
  have he : SectionFour.symplecticComplexification.toLieHom
      (SectionFour.symplecticComplexification.symm X) = X :=
    SectionFour.symplecticComplexification.apply_symm_apply X
  have hc (c : ℂ) (Y : LieAlgebra.Symplectic.sp I ℝ) :
      SectionFour.symplecticComplexification.toLieHom (c ⊗ₜ[ℝ] Y) =
        c • SectionFour.symplecticRealInclusion Y := SectionFour.symplecticComplexification_tmul c Y
  rw [he, map_add, hc, hc, one_smul]
  apply Subtype.ext
  ext i j
  apply Complex.ext <;> simp [SectionFour.symplecticComplexPart,
    SectionFour.symplecticRealInclusion, Complex.mul_re, Complex.mul_im]

theorem minusculeCartan_mem_iff (X : LieAlgebra.Symplectic.sp I ℂ) :
    X ∈ minusculeCartan ↔ X.val.IsDiag := by
  let e := SectionFour.symplecticComplexification (I := I)
  have he : X ∈ minusculeCartan ↔
      e.symm X ∈ complexifiedLieSubalgebra (symplecticDiagonalCartan (ι := I)) := by
    constructor
    · rintro ⟨Y, hY, hYX⟩
      change Y ∈ complexifiedLieSubalgebra (symplecticDiagonalCartan (ι := I)) at hY
      change e Y = X at hYX
      have hy : e.symm X = Y := by rw [← hYX]; exact e.symm_apply_apply Y
      rw [hy]
      exact hY
    · exact fun h ↦ ⟨e.symm X, h, e.apply_symm_apply X⟩
  have hr : complexificationPart Complex.reLm (e.symm X) =
      SectionFour.symplecticComplexPart Complex.reLm X := by
    rw [minusculeComplexification_symm]
    simp [map_add, complexificationPart_tmul]
  have hi : complexificationPart Complex.imLm (e.symm X) =
      SectionFour.symplecticComplexPart Complex.imLm X := by
    rw [minusculeComplexification_symm]
    simp [map_add, complexificationPart_tmul]
  rw [he, mem_complexifiedLieSubalgebra_iff, hr, hi]
  constructor
  · rintro ⟨hR, hI⟩ i j hij
    exact Complex.ext (hR hij) (hI hij)
  · intro h
    constructor <;> intro i j hij
    · change (X.val i j).re = 0
      rw [h hij]
      rfl
    · change (X.val i j).im = 0
      rw [h hij]
      rfl

end ClassicalFPP.SectionFive
