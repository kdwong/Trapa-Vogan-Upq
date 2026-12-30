import ClassicalFPP.SectionFiveQuaternionicCompactBlocks
import ClassicalFPP.SectionFiveQuaternionicCompactTangent
import ClassicalFPP.ProductCoordinateTangentEquiv
import ClassicalFPP.SectionFourOriginalCartanPair

/-! The full original compact tangent inclusion for the quaternionic signature pair. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)

abbrev quaternionicCompactProductCoordinateAlgebra :=
  quaternionicCompactCoordinateAlgebra p ⊗[ℝ] quaternionicCompactCoordinateAlgebra q

local notation "A" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] A
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "g" => LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ
local notation "spP" => LieAlgebra.Symplectic.sp (Fin p) ℂ
local notation "spQ" => LieAlgebra.Symplectic.sp (Fin q) ℂ
local notation "E" => quaternionicCompactBlockCoordinates (Fin p) (Fin q)

def quaternionicCompactProductDefiningLieEquiv : AlgebraicGroupLieAlgebra ℂ B ≃ₗ⁅ℂ⁆ (spP × spQ) :=
  (productCoordinateTangentEquiv (quaternionicCompactCoordinateAlgebra p)
    (quaternionicCompactCoordinateAlgebra q)).trans
      { __ := (quaternionicCompactDefiningLieEquiv p).toLinearEquiv.prodCongr
          (quaternionicCompactDefiningLieEquiv q).toLinearEquiv
        map_lie' {X Y} := Prod.ext ((quaternionicCompactDefiningLieEquiv p).map_lie X.1 Y.1)
          ((quaternionicCompactDefiningLieEquiv q).map_lie X.2 Y.2) }

def quaternionicCompactOriginalTangentInclusion : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] g₀ :=
  (quaternionicSymplecticComplexification ε hε).symm.toLieHom.comp
    ((quaternionicCompactBlockLieHom (Fin p) (Fin q)).comp
      (quaternionicCompactProductDefiningLieEquiv p q).toLieHom)

theorem quaternionicCompactOriginalTangentInclusion_matrix (Z : AlgebraicGroupLieAlgebra ℂ B) :
    (quaternionicSymplecticComplexification ε hε (quaternionicCompactOriginalTangentInclusion p q Z)).val =
      (E).symm (Matrix.fromBlocks (quaternionicCompactProductDefiningLieEquiv p q Z).1.val 0 0
        (quaternionicCompactProductDefiningLieEquiv p q Z).2.val) :=
  congrArg Subtype.val ((quaternionicSymplecticComplexification ε hε).apply_symm_apply _)

theorem quaternionicCompactOriginalTangentInclusion_injective :
    Function.Injective (quaternionicCompactOriginalTangentInclusion p q) := by
  intro Z W h
  apply (quaternionicCompactProductDefiningLieEquiv p q).injective
  apply quaternionicCompactBlockLieHom_injective (Fin p) (Fin q)
  apply (quaternionicSymplecticComplexification ε hε).symm.injective
  exact h

theorem quaternionicCompactOriginalTangentInclusion_range :
    (quaternionicCompactOriginalTangentInclusion p q).range =
      complexifiedLieSubalgebra (fixedLieSubalgebra (quaternionicSymplecticCartan ε hε)) := by
  let e := quaternionicSymplecticComplexification ε hε
  apply LieSubalgebra.ext
  intro z
  rw [complexified_fixed_iff _ (quaternionicSymplecticCartan_involutive ε hε)]
  constructor
  · rintro ⟨Z, rfl⟩
    have hx : e (quaternionicCompactOriginalTangentInclusion p q Z) ∈
        (quaternionicCompactBlockLieHom (Fin p) (Fin q)).range :=
      ⟨quaternionicCompactProductDefiningLieEquiv p q Z, (e.apply_symm_apply _).symm⟩
    apply e.injective
    apply Subtype.ext
    exact (quaternionicSymplecticComplexification_theta ε hε _).trans
      ((quaternionicCompactBlockLieHom_range_iff (Fin p) (Fin q) _).mp hx)
  · intro hz
    have hx : e z ∈ (quaternionicCompactBlockLieHom (Fin p) (Fin q)).range := by
      apply (quaternionicCompactBlockLieHom_range_iff (Fin p) (Fin q) _).mpr
      exact (quaternionicSymplecticComplexification_theta ε hε z).symm.trans
        (congrArg (fun w : ℂ ⊗[ℝ] g₀ ↦ (e w).val) hz)
    obtain ⟨Y, hY⟩ := hx
    obtain ⟨Z, hZ⟩ := (quaternionicCompactProductDefiningLieEquiv p q).surjective Y
    refine ⟨Z, ?_⟩
    apply e.injective
    change e (e.symm (quaternionicCompactBlockLieHom (Fin p) (Fin q)
      (quaternionicCompactProductDefiningLieEquiv p q Z))) = e z
    exact (e.apply_symm_apply _).trans
      ((congrArg (quaternionicCompactBlockLieHom (Fin p) (Fin q)) hZ).trans hY)

end ClassicalFPP.SectionFive
