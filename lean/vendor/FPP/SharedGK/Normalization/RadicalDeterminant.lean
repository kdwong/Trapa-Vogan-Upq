import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.LeviProjections
import ClassicalFPP.ParabolicRationalNormalization

/-! Agreement of the two descriptions of the positive determinant character. -/

noncomputable section
open Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (hb : IsLinearlyReductive.{0} B)

local notation "π" => positiveProjection Q hb
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The kernel of the parabolic projection is the positive nilradical. -/
def radicalEquiv : (π).radical.V ≃ₗ[ℂ] Q.u where
  toFun v := ⟨(π).radicalInclusion v,
    (positiveProjection_kernel Q hb _).mp ((π).radicalInclusion_mem v)⟩
  invFun x := (π).ofKernel (LieSubalgebra.inclusion Q.radical_le_parabolic x)
    ((positiveProjection_kernel Q hb _).mpr x.property)
  left_inv _ := (π).radicalInclusion_injective rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem radicalEquiv_lie (x : Q.l) (v : (π).radical.V) :
    radicalEquiv Q hb ((π).radical.lieAction x v) =
      Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic x) (radicalEquiv Q hb v) := by
  apply Subtype.ext
  exact (congrArg (fun y : Q.q ↦ (y : 𝔤)) ((π).radicalInclusion_lie x v)).trans
    (Q.radical_lie (LieSubalgebra.inclusion Q.levi_le_parabolic x) (radicalEquiv Q hb v)).symm

theorem radicalEquiv_compact (k : Points B) (v : (π).radical.V) :
    radicalEquiv Q hb ((π).radical.compactAction k v) =
      atPoint k.ofConv Q.radicalCoaction (radicalEquiv Q hb v) := by
  apply Subtype.ext
  refine (congrArg (fun y : Q.q ↦ (y : 𝔤)) ((π).radicalInclusion_compact k v)).trans ?_
  exact atPoint_natural k.ofConv Q.u.incl.toLinearMap Q.radical_adjoint (radicalEquiv Q hb v)

/-- The derivative is the trace on all positive radical root spaces. -/
theorem positiveDeterminant_differential (x : Q.l) :
    (π).determinant.differential x = Q.determinantTrace x := by
  letI : FiniteDimensional ℂ (π).radical.V := (π).finite_radical
  let e := radicalEquiv Q hb
  refine (GKCoordinates.determinantCharacter_one_apply (P := standard (levi Q hb))
    (π).radical.coaction (π).radical.lieAction (π).radical.coaction_equations x).trans ?_
  let T := Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic x)
  have eq : e.conj ((π).radical.lieAction x) = T := by
    apply LinearMap.ext
    intro y
    exact (radicalEquiv_lie Q hb x (e.symm y)).trans (congrArg T (e.apply_symm_apply y))
  exact (LinearMap.trace_conj' _ e).symm.trans (congrArg (LinearMap.trace ℂ Q.u) eq)

/-- The character agrees on every component of the compact Levi. -/
theorem positiveDeterminant_value :
    (π).determinant.value.val = Q.determinantCharacter := by
  letI : FiniteDimensional ℂ (π).radical.V := (π).finite_radical
  let e := radicalEquiv Q hb
  refine (GKCoordinates.determinantCharacter_one_value (P := standard (levi Q hb))
    (π).radical.coaction (π).radical.lieAction (π).radical.coaction_equations).trans ?_
  apply (restrictedPresentation Q hb).separates
  intro p
  have eq : e.conj (atPoint p (π).radical.coaction) = atPoint p Q.radicalCoaction := by
    apply LinearMap.ext
    intro y
    refine (congrArg e ((π).radical_evaluation (WithConv.toConv p) (e.symm y))).trans ?_
    exact (radicalEquiv_compact Q hb (WithConv.toConv p) (e.symm y)).trans
      (congrArg (atPoint p Q.radicalCoaction) (e.apply_symm_apply y))
  exact (det_atPoint p (π).radical.coaction).symm.trans
    ((LinearMap.det_conj _ e).symm.trans
      ((congrArg (fun a : Module.End ℂ Q.u ↦ a.det) eq).trans (det_atPoint p Q.radicalCoaction)))

end ClassicalFPP.ABPTV
