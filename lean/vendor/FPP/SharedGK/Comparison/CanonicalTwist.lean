import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.CompactLevi
import SharedGK.Normalization.RadicalDeterminant
import ClassicalFPP.RightCohomologicalFunctor

/-! Normalization and inflation for the same algebraic group. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

local notation "π" => positiveProjection Q hb
local notation "ν" => negativeProjection Q hb

private def determinantComponent (Z : GK.{0} (levi Q hb)) :
    letI := restrictedPresentation Q hb
    Q.normalizedLevi Z ≅ (π).twist.obj Z := by
  letI := restrictedPresentation Q hb
  let W : Representations.{0} Q.leviPair := Z
  let L := Q.leviPresentation
  refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ?_ ?_
  · intro k v
    change Z.V at v
    refine (LinearMap.congr_fun (DFunLike.congr_fun
      (Representations.action_coaction (Q.normalizedLevi W)) k) v).symm.trans ?_
    refine (L.action_apply (Q.normalizedLevi W).coaction k v).trans ?_
    refine (Q.normalizedLevi_atPoint_action W k.ofConv v).trans ?_
    refine Eq.trans ?_ (GK.twisted_compactAction (π).determinant Z k v).symm
    exact congrArg₂ (fun (c : ℂ) (x : Z.V) ↦ c • x)
      (congrArg k.ofConv (positiveDeterminant_value Q hb).symm)
      ((L.action_apply W.coaction k v).symm.trans
        (LinearMap.congr_fun (DFunLike.congr_fun W.action_coaction k) v))
  · intro x v
    change Z.V at v
    refine (Q.leviDeterminantTwist_apply W.action x v).trans ?_
    refine Eq.trans ?_ (GK.twisted_lieAction (π).determinant Z x v).symm
    exact congrArg (fun a : ℂ ↦ Z.lieAction x v + a • v)
      (positiveDeterminant_differential Q hb x).symm

/-- Twisting by the top exterior power of the radical. -/
def determinantIdentity :
    letI := restrictedPresentation Q hb
    Q.determinantFunctor ≅ (π).twist := by
  letI := restrictedPresentation Q hb
  exact NatIso.ofComponents (determinantComponent Q hb) (fun _ ↦ GK.hom_ext rfl)

def inflationIdentity :
    letI := restrictedPresentation Q hb
    Q.parabolicInflationFunctor ≅ (π).inflate := by
  letI := restrictedPresentation Q hb
  exact NatIso.ofComponents (fun Z ↦ by
    refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ?_ (fun _ _ ↦ rfl)
    intro k v
    exact LinearMap.congr_fun (DFunLike.congr_fun (Representations.action_coaction
      (P := Q.leviPair) Z) k) v) (fun _ ↦ GK.hom_ext rfl)

def oppositeInflationIdentity :
    letI := restrictedPresentation Q hb
    Q.oppositeInflationFunctor ≅ (ν).inflate := by
  letI := restrictedPresentation Q hb
  exact NatIso.ofComponents (fun Z ↦ by
    refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ?_ (fun _ _ ↦ rfl)
    intro k v
    exact LinearMap.congr_fun (DFunLike.congr_fun (Representations.action_coaction
      (P := Q.leviPair) Z) k) v) (fun _ ↦ GK.hom_ext rfl)

end ClassicalFPP.ABPTV
